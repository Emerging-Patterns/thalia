# Values of every kind go into a real file and come back; what isn't as declared
# is told; upgrades; and steps that refuse. Run in an empty directory.
import Base
import ezjson@1.10.0.0/main.bend as Json
import ../main.bend as Db
import ./reasons.bend as Reasons

# --- the database ---

def first() -> List<&2, String>:
  ["CREATE TABLE things (id INTEGER PRIMARY KEY, name TEXT NOT NULL UNIQUE, amount REAL, size INT, below INT, yes INT, perhaps INT, tags TEXT, any TEXT, state TEXT NOT NULL DEFAULT 'new' CHECK (state IN ('new', 'old')))"]

def second() -> List<&2, String>:
  ["CREATE TABLE notes (thing INT REFERENCES things(id), says TEXT NOT NULL)",
    "INSERT INTO notes (says) VALUES ('from the upgrade')"]

def broken() -> List<&2, String>:
  ["INSERT INTO notes (says) VALUES ('half')", "CREATE TABLE notes (x)"]

def both() -> List<&2, List<&2, String>>:
  [first(), second()]

# --- its rows ---

def thing() -> Db.Shape():
  Db.record([
    Db.field("name", Db.text()),
    Db.field("amount", Db.nullable(Db.decimal())),
    Db.field("size", Db.decimal()),
    Db.field("below", Db.integer()),
    Db.field("yes", Db.flag()),
    Db.optional("perhaps", "", Db.flag()),
    Db.field("tags", Db.list(Db.text())),
    Db.field("any", Db.any())])

def brief() -> Db.Shape():
  Db.record([Db.field("size", Db.decimal()), Db.field("name", Db.text())])

def counted() -> Db.Shape():
  Db.record([Db.field("things", Db.whole()), Db.field("notes", Db.whole())])

def add_all() -> Db.Query():
  Db.insert_all("things", thing(),
    "ON CONFLICT (name) DO UPDATE SET size = excluded.size")

def every() -> Db.Query():
  Db.select(Nil{}, thing(), "SELECT * FROM things ORDER BY id")

def named() -> Db.Query():
  Db.select([Db.field("name", Db.text())], brief(),
    "SELECT *, 'a :name in quotes' AS more FROM things WHERE name = :name AND :name IS NOT NULL")

def aged() -> Db.Query():
  Db.change([Db.field("state", Db.text()), Db.field("name", Db.nullable(Db.text()))],
    brief(), "UPDATE things SET state = :state WHERE name = coalesce(:name, name)")

def note() -> Db.Query():
  Db.change([Db.field("thing", Db.whole()), Db.field("says", Db.nullable(Db.text()))],
    Db.nothing(), "INSERT INTO notes (thing, says) VALUES (:thing, :says)")

def counts() -> Db.Query():
  Db.select(Nil{}, counted(),
    "SELECT (SELECT count(*) FROM things) AS things, (SELECT count(*) FROM notes) AS notes")

def number() -> Db.Shape():
  Db.record([Db.field("things", Db.whole())])

# a null in JSON is NULL in its column
def without_any() -> Db.Query():
  Db.select(Nil{}, number(),
    "SELECT count(*) AS things FROM things WHERE any IS NULL")

def as_text() -> Db.Shape():
  Db.record([Db.field("size", Db.text())])

# a row whose size is declared as a text, which it isn't
def misread() -> Db.Query():
  Db.select(Nil{}, as_text(), "SELECT size FROM things")

# a column that the table hasn't
def misnamed() -> Db.Query():
  Db.select(Nil{}, Db.record([Db.field("sise", Db.text())]),
    "SELECT size FROM things")

def misgiven() -> Db.Query():
  Db.change(Nil{}, Db.record([Db.field("sise", Db.text())]),
    "UPDATE things SET size = size")

def misput() -> Db.Query():
  Db.insert("things", Db.record([Db.field("sise", Db.text())]), Db.nothing(), "")

def odd_name() -> String:
  "it's \"é😀\"\n:name \\ ?1"

def one() -> Db.Of(thing()):
  Db.make(thing())("name", odd_name(), "amount", Some{Db.digits("0.1")}, "size",
    Db.digits("1735500000123456789"), "below", Db.minus(7), "yes", True{},
    "perhaps", None{}, "tags", ["x", "", "y'z"], "any", Json.null())

def two() -> Db.Of(thing()):
  Db.make(thing())("name", "", "amount", None{}, "size",
    Db.digits("-9223372036854775808"), "below", Db.plus(4294967295), "yes",
    False{}, "perhaps", Some{True{}}, "tags", Nil{}, "any",
    Json.arr([Json.num("12.50"), Json.obj([("k", Json.bool(False{}))]),
      Json.str("q")]))

# --- telling ---

def told(+shape: Db.Shape(), says: String, r: Db.Reply(Db.Of(shape))) -> IO(Unit):
  match r:
    case Done{value}:
      IO.print(says ++ ": " ++ Db.print(shape, value))
    case Fail{+refusal}:
      IO.print(says ++ ": refused " ++ Reasons.reason(refusal) ++ ", " ++ Db.why(refusal))

def tell(
  +shape: Db.Shape(),
  says: String,
  act: IO(Db.Reply(Db.Of(shape)))
) -> IO(Unit):
  IO.bind(Db.Reply(Db.Of(shape)), Unit, act, r => told(shape, says, r))

# --- steps ---

# writes twice, the second time against the rules
def half(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.write(U32, db, +conn =>
    Db.then(U32, U32, Db.run(note(), conn)("thing", 1, "says", Some{"kept?"}),
      _n => Db.run(note(), conn)("thing", 1, "says", None{})))

# is done with its writes and then changes its mind
def regrets(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.write(U32, db, +conn =>
    Db.then(U32, U32, Db.run(note(), conn)("thing", 1, "says", Some{"kept?"}),
      _n => IO.pure(Db.Reply(U32), Db.refuse(U32, "on second thought"))))

def writes_in_read(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.read(U32, db, conn =>
    Db.run(note(), conn)("thing", 1, "says", Some{"x"}))

def lone(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.write(U32, db, conn =>
    Db.run(note(), conn)("thing", 99, "says", Some{"no such thing"}))

def tell_counts(+db: Db.Db) -> IO(Unit):
  tell(Db.list(counted()), "  has", Db.read(List<&2, Db.Of(counted())>, db,
    conn => Db.all(counts(), conn)))

def with(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    tell(Db.whole(), "  added", Db.write(U32, db, conn =>
      Db.run(add_all(), conn)("rows", [one(), two()])))
    tell(Db.list(thing()), "  every", Db.read(List<&2, Db.Of(thing())>, db,
      conn => Db.all(every(), conn)))
    tell(Db.nullable(brief()), "  by name", Db.read(Maybe<&2, Db.Of(brief())>, db,
      conn => Db.first(named(), conn)("name", odd_name())))
    tell(Db.nullable(brief()), "  no such name",
      Db.read(Maybe<&2, Db.Of(brief())>, db,
        conn => Db.first(named(), conn)("name", "x' OR 1 --")))
    tell(Db.list(brief()), "  aged", Db.write(List<&2, Db.Of(brief())>, db,
      conn => Db.all(aged(), conn)("state", "old", "name", Some{""})))
    tell(Db.nullable(number()), "  with no any",
      Db.read(Maybe<&2, Db.Of(number())>, db,
        conn => Db.first(without_any(), conn)))
    tell(Db.list(brief()), "  against a CHECK",
      Db.write(List<&2, Db.Of(brief())>, db,
        conn => Db.all(aged(), conn)("state", "odd", "name", None{})))
    tell(Db.whole(), "  half a step", half(db))
    tell(Db.whole(), "  a step that regrets", regrets(db))
    tell(Db.whole(), "  a write in a step that reads", writes_in_read(db))
    tell(Db.whole(), "  a note on no thing", lone(db))
    tell_counts(db)
    tell(Db.list(as_text()), "  misread", Db.read(List<&2, Db.Of(as_text())>, db,
      conn => Db.all(misread(), conn)))

# --- opening ---

def opened(
  says: String,
  r: Db.Reply(Db.Db),
  go: Db.Db -> IO(Unit)
) -> IO(Unit):
  match r:
    case Done{+db}:
      do IO<Unit>:
        IO.print(says ++ ": open")
        go(db)
        _shut : Db.Reply(Unit) <- Db.close(db)
        return Unit{}
    case Fail{+refusal}:
      IO.print(says ++ ": refused " ++ Reasons.reason(refusal) ++ ", " ++ Db.why(refusal))

def opens(
  says: String,
  act: IO(Db.Reply(Db.Db)),
  go: Db.Db -> IO(Unit)
) -> IO(Unit):
  IO.bind(Db.Reply(Db.Db), Unit, act, r => opened(says, r, go))

def main() -> IO(Unit):
  do IO<Unit>:
    opens("new", Db.open("values.db", 1000, both(),
      [add_all(), every(), named(), aged(), note(), counts(), misread()]),
      db => with(db))
    opens("again", Db.open("values.db", 1000, both(), Nil{}),
      db => tell_counts(db))
    opens("by an older program", Db.open("values.db", 1000, [first()], Nil{}),
      db => tell_counts(db))
    opens("with an upgrade that fails", Db.open("values.db", 1000,
      [first(), second(), broken()], Nil{}), db => tell_counts(db))
    opens("after it", Db.open("values.db", 1000, both(), Nil{}),
      db => tell_counts(db))
    opens("with a query that reads no column", Db.open("values.db", 1000,
      both(), [every(), misnamed()]), db => tell_counts(db))
    opens("with a query that gives back no column", Db.open("values.db", 1000,
      both(), [every(), misgiven()]), db => tell_counts(db))
    opens("with a query that sets no column", Db.open("values.db", 1000,
      both(), [every(), misput()]), db => tell_counts(db))
    opens("in no folder", Db.open("/no/such/folder/x.db", 1000, Nil{}, Nil{}),
      db => tell_counts(db))
