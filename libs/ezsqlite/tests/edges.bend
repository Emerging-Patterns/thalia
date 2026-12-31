# What lies at the edge: a trigger that refuses a change, a blob, a NUL in a text,
# SQLite ending a transaction by itself and a step that leaves the connection
# refusing writes. Run in an empty directory.
import Base
import ../main.bend as Db
import ./reasons.bend as Reasons

def upgrades() -> List<&2, List<&2, String>>:
  [["CREATE TABLE notes (id INTEGER PRIMARY KEY, text TEXT NOT NULL, done INT NOT NULL DEFAULT 0, raw BLOB)",
    "INSERT INTO notes VALUES (1, 'one', 0, x'00ff')",
    "CREATE TRIGGER stays BEFORE UPDATE OF done ON notes WHEN old.done AND NOT new.done BEGIN SELECT RAISE(ABORT, 'a note stays done'); END",
    "CREATE TRIGGER ends BEFORE DELETE ON notes BEGIN SELECT RAISE(ROLLBACK, 'the whole transaction is over'); END"]]

def note() -> Db.Shape():
  Db.record([Db.field("id", Db.whole()), Db.field("text", Db.text()),
    Db.field("done", Db.flag())])

def blob() -> Db.Shape():
  Db.record([Db.field("raw", Db.text())])

def lengths() -> Db.Shape():
  Db.record([Db.field("length", Db.whole()), Db.field("bytes", Db.whole()), Db.field("back", Db.text())])

def every() -> Db.Query():
  Db.select(Nil{}, note(), "SELECT * FROM notes ORDER BY id")

def raws() -> Db.Query():
  Db.select(Nil{}, blob(), "SELECT raw FROM notes")

def flags() -> Db.Shape():
  Db.record([Db.field("done", Db.nullable(Db.flag()))])

def flagged() -> Db.Query():
  Db.select(Nil{}, flags(),
    "SELECT column1 AS done FROM (VALUES (1), (0), (NULL))")

# a flag is 1 or 0
def misflagged() -> Db.Query():
  Db.select(Nil{}, flags(), "SELECT 2 AS done")

def sets() -> Db.Query():
  Db.change([Db.field("done", Db.flag())], Db.nothing(),
    "UPDATE notes SET done = :done WHERE id = 1")

def adds() -> Db.Query():
  Db.insert("notes", note(), Db.nothing(), "")

def deletes() -> Db.Query():
  Db.change(Nil{}, Db.nothing(), "DELETE FROM notes")

def begins() -> Db.Query():
  Db.change(Nil{}, Db.nothing(), "BEGIN")

def locks() -> Db.Query():
  Db.change(Nil{}, Db.nothing(), "PRAGMA query_only = ON")

def length() -> Db.Query():
  Db.select([Db.field("txt", Db.text())],
    lengths(),
    "SELECT length(:txt) AS length, octet_length(:txt) AS bytes, :txt AS back")

def told(-A: Data, +says: String, r: Db.Reply(A), show: A -> String) -> IO(Unit):
  match r:
    case Done{value}:
      IO.print(says ++ ": " ++ show(value))
    case Fail{+refusal}:
      IO.print(says ++ ": refused " ++ Reasons.reason(refusal) ++ ", " ++ Db.why(refusal))

def tell(
  -A: Data,
  +says: String,
  act: IO(Db.Reply(A)),
  show: A -> String
) -> IO(Unit):
  IO.bind(Db.Reply(A), Unit, act, r => told(A, says, r, show))

def rows(+of: Db.Shape(), all: List<&2, Db.Of(of)>) -> String:
  Db.print(Db.list(of), all)

# goes on after a refusal, which a step may
def swallow(-A: Data, act: IO(Db.Reply(A)), go: IO(Db.Reply(U32))) -> IO(Db.Reply(U32)):
  IO.bind(Db.Reply(A), Db.Reply(U32), act, _r => go)

# a step that changes rows, and how many
def counts(
  +says: String,
  +db: Db.Db,
  act: Db.Conn -> IO(Db.Reply(U32))
) -> IO(Unit):
  tell(U32, says, Db.write(U32, db, act), n => U32.show(n))

# a step that reads rows, and the rows
def lists(
  +of: Db.Shape(),
  +says: String,
  +db: Db.Db,
  act: Db.Conn -> IO(Db.Reply(List<&2, Db.Of(of)>))
) -> IO(Unit):
  tell(List<&2, Db.Of(of)>, says, Db.read(List<&2, Db.Of(of)>, db, act),
    all => rows(of, all))

# a note is added
def add(+id: U32, conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.run(adds(), conn)("id", id, "text", "more", "done", False{})

# a note is added, and then the step refuses
def add_then_no(+id: U32, conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.then(U32, U32, add(id, conn), _n => IO.pure(Db.Reply(U32), Db.refuse(U32, "no")))

def ok() -> IO(Db.Reply(U32)):
  IO.pure(Db.Reply(U32), Done{1})

# SQLite ends the transaction, and the step goes on with a BEGIN of its own
def begun(conn: Db.Conn, end: IO(Db.Reply(U32))) -> IO(Db.Reply(U32)):
  +conn : Db.Conn = conn
  swallow(U32, Db.run(deletes(), conn),
    swallow(U32, Db.run(begins(), conn), end))

def does(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    counts("done", db, conn => Db.run(sets(), conn)("done", True{}))
    counts("not done any more", db, conn =>
      Db.run(sets(), conn)("done", False{}))
    lists(blob(), "a blob", db, conn => Db.all(raws(), conn))
    lists(flags(), "flags", db, conn => Db.all(flagged(), conn))
    lists(flags(), "a 2 for a flag", db, conn => Db.all(misflagged(), conn))
    lists(lengths(), "a NUL", db, conn =>
      Db.all(length(), conn)("txt", "a\0b"))
    counts("a refusal that ABORTs, then more, then No", db, +conn =>
      swallow(U32, Db.run(sets(), conn)("done", False{}),
        add_then_no(2, conn)))
    lists(note(), "  has", db, conn => Db.all(every(), conn))
    counts("a refusal that ROLLBACKs, then more, then No", db, +conn =>
      swallow(U32, Db.run(deletes(), conn), add_then_no(3, conn)))
    lists(note(), "  has", db, conn => Db.all(every(), conn))
    counts("a refusal that ROLLBACKs, then more, then Ok", db, +conn =>
      swallow(U32, Db.run(deletes(), conn),
        swallow(U32, add(4, conn), ok())))
    counts("a write before a refusal that ROLLBACKs, then Ok", db, +conn =>
      swallow(U32, add(5, conn), swallow(U32, Db.run(deletes(), conn), ok())))
    counts("the next step", db, conn => add(6, conn))
    lists(note(), "  has", db, conn => Db.all(every(), conn))
    counts("a BEGIN after a ROLLBACK, then No", db, conn =>
      begun(conn, IO.pure(Db.Reply(U32), Db.refuse(U32, "no"))))
    counts("the next step", db, conn => add(7, conn))
    counts("a BEGIN after a ROLLBACK, then Ok", db, conn => begun(conn, ok()))
    counts("the next step", db, conn => add(8, conn))
    counts("a step that turns query_only on", db, conn => Db.run(locks(), conn))
    counts("the next step", db, conn => add(9, conn))
    lists(note(), "  has", db, conn => Db.all(every(), conn))

def opened(r: Db.Reply(Db.Db)) -> IO(Unit):
  match r:
    case Done{+db}:
      does(db)
    case Fail{+refusal}:
      IO.print(Reasons.reason(refusal) ++ " " ++ Db.why(refusal))

def main() -> IO(Unit):
  IO.bind(Db.Reply(Db.Db), Unit, Db.open("edges.db", 1000, upgrades(),
    [every(), raws(), sets(), adds(), deletes(), length(), begins(), locks()]), r => opened(r))
