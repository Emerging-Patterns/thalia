# Which constraint broke, by SQLite's own extended numbers, and what
# `on_unique` and `on_foreign` make of each: the status and the message of the
# `stop`, or the refusal as it was. After each, the items there are: nothing a
# refused step wrote is kept. What is printed is in tests/constraints.txt.
import Base
import ../main.bend as Db
import ./reasons.bend as Reasons

def upgrades() -> List<&2, List<&2, String>>:
  [["CREATE TABLE items (id INTEGER PRIMARY KEY, title TEXT NOT NULL UNIQUE, price INT CHECK (price > 0))",
    "CREATE TABLE loans (item INT PRIMARY KEY REFERENCES items(id), who TEXT)",
    "CREATE TABLE later (item INT REFERENCES items(id) DEFERRABLE INITIALLY DEFERRED)",
    "CREATE TABLE rows (x INT)",
    "INSERT INTO items VALUES (1, 'Dune', 1)",
    "INSERT INTO loans VALUES (1, 'ann')",
    "INSERT INTO rows (rowid, x) VALUES (1, 1)"]]

# a row before the fault, so that a step that keeps something would show
def wrote() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT INTO items VALUES (9, 'kept', 1)")

def title() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT INTO items VALUES (2, 'Dune', 1)")

def key() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT INTO loans VALUES (1, 'bob')")

def rowid() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT INTO rows (rowid, x) VALUES (1, 2)")

def missing() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT INTO loans VALUES (99, 'bob')")

def deferred() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT INTO later VALUES (99)")

def untitled() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT INTO items VALUES (3, NULL, 1)")

def free() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT INTO items VALUES (3, 'free', 0)")

def every() -> Db.Query():
  Db.select([], Db.record([Db.field("id", Db.whole())]),
    "SELECT id FROM items ORDER BY id")

def queries() -> List<&2, Db.Query()>:
  [wrote(), title(), key(), rowid(), missing(), deferred(), untitled(), free(),
    every()]

def told(got: Db.Reply(U32)) -> String:
  match got:
    case Done{_}:
      "done"
    case Fail{+refusal}:
      U32.show(Db.status(refusal)) ++ " " ++ Reasons.reason(refusal) ++ ": "
        ++ Db.why(refusal)

# a write of the good row and then the faulty one, both helpers around the whole
# of it
def tried(
  +db: Db.Db,
  says: String,
  fault: Db.Conn -> IO(Db.Reply(U32))
) -> IO(Unit):
  IO.bind(Db.Reply(U32), Unit,
    Db.on_foreign(U32,
      Db.on_unique(U32,
        Db.write(U32, db, +conn =>
          Db.then(U32, U32, Db.run(wrote(), conn),
            _n => fault(conn))),
        409, [], "taken"),
      404, [], "no such item"),
    got => IO.print(says ++ ": " ++ told(got)))

# a deferred key with the helper around the query only: it fails at COMMIT, past
# it
def inside(+db: Db.Db) -> IO(Unit):
  IO.bind(Db.Reply(U32), Unit,
    Db.write(U32, db, conn =>
      Db.on_foreign(U32, Db.run(deferred(), conn), 404, [], "no such item")),
    got => IO.print("a deferred key, asked inside the step: " ++ told(got)))

def shown(got: Db.Reply(List<&2, Db.Of(Db.record([Db.field("id", Db.whole())]))>)) -> String:
  match got:
    case Done{rows}:
      Db.print(Db.list(Db.record([Db.field("id", Db.whole())])), rows)
    case Fail{refusal}:
      Db.why(refusal)

def left(+db: Db.Db) -> IO(Unit):
  IO.bind(Db.Reply(List<&2, Db.Of(Db.record([Db.field("id", Db.whole())]))>), Unit,
    Db.read(List<&2, Db.Of(Db.record([Db.field("id", Db.whole())]))>, db,
      conn => Db.all(every(), conn)),
    got => IO.print("items: " ++ shown(got)))

def with(opened: Db.Reply(Db.Db)) -> IO(Unit):
  match opened:
    case Fail{refusal}:
      IO.print(Db.why(refusal))
    case Done{+db}:
      do IO<Unit>:
        tried(db, "a title taken", conn => Db.run(title(), conn))
        tried(db, "a primary key taken", conn => Db.run(key(), conn))
        tried(db, "a rowid taken", conn => Db.run(rowid(), conn))
        tried(db, "a key to nothing", conn => Db.run(missing(), conn))
        tried(db, "a deferred key to nothing", conn => Db.run(deferred(), conn))
        inside(db)
        tried(db, "no title", conn => Db.run(untitled(), conn))
        tried(db, "a price of 0", conn => Db.run(free(), conn))
        left(db)

def main() -> IO(Unit):
  IO.bind(Db.Reply(Db.Db), Unit,
    Db.open(":memory:", 1000, upgrades(), queries()),
    opened => with(opened))
