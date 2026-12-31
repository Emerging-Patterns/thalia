# What SQLite could not do, told apart: each constraint, a database that can't
# be written, one with no room, and a file that is none (tests/files.sh makes
# it). What is printed is in tests/faults.txt.
import Base
import ../main.bend as Db
import ./reasons.bend as Reasons

def first() -> Db.Query():
  Db.change([], Db.nothing(),
    "INSERT INTO notes (title, author) VALUES ('a', 1)")

def untitled() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT INTO notes (author) VALUES (1)")

def orphan() -> Db.Query():
  Db.change([], Db.nothing(),
    "INSERT INTO notes (title, author) VALUES ('b', 7)")

def empty() -> Db.Query():
  Db.change([], Db.nothing(),
    "INSERT INTO notes (title, author) VALUES ('', 1)")

def locked() -> Db.Query():
  Db.change([], Db.nothing(), "PRAGMA query_only = ON")

def small() -> Db.Query():
  Db.change([], Db.nothing(), "PRAGMA max_page_count = 1")

def large() -> Db.Query():
  Db.change([], Db.nothing(),
    "INSERT INTO notes (title, author) VALUES (hex(randomblob(100000)), 1)")

def queries() -> List<&2, Db.Query()>:
  [first(), untitled(), orphan(), empty(), locked(), small(), large()]

def upgrades() -> List<&2, List<&2, String>>:
  [["CREATE TABLE authors (id INTEGER PRIMARY KEY)",
    "INSERT INTO authors VALUES (1)",
    "CREATE TABLE notes (id INTEGER PRIMARY KEY, title TEXT NOT NULL UNIQUE CHECK (length(title) > 0), author INTEGER NOT NULL REFERENCES authors (id))"]]

def said(says: String, got: Db.Reply(U32)) -> IO(Unit):
  match got:
    case Done{_}:
      IO.print(says ++ ": done")
    case Fail{+refusal}:
      IO.print(says ++ ": " ++ Reasons.reason(refusal) ++ ", " ++ Db.why(refusal))

# a step that changes
def tried(
  says: String,
  +db: Db.Db,
  act: Db.Conn -> IO(Db.Reply(U32))
) -> IO(Unit):
  IO.bind(Db.Reply(U32), Unit, Db.write(U32, db, act), got => said(says, got))

def with(got: Db.Reply(Db.Db)) -> IO(Unit):
  match got:
    case Fail{+refusal}:
      IO.print("not open: " ++ Reasons.reason(refusal) ++ ", " ++ Db.why(refusal))
    case Done{+db}:
      do IO<Unit>:
        tried("a first one", db, conn => Db.run(first(), conn))
        tried("the same again", db, conn => Db.run(first(), conn))
        tried("without a title", db, conn => Db.run(untitled(), conn))
        tried("by no author", db, conn => Db.run(orphan(), conn))
        tried("with an empty title", db, conn => Db.run(empty(), conn))
        tried("while nothing may be written", db, +conn =>
          Db.then(U32, U32, Db.run(locked(), conn),
            _n => Db.run(first(), conn)))
        tried("with no room", db, +conn =>
          Db.then(U32, U32, Db.run(small(), conn),
            _n => Db.run(large(), conn)))

def other(got: Db.Reply(Db.Db)) -> IO(Unit):
  match got:
    case Fail{+refusal}:
      IO.print("not a database: " ++ Reasons.reason(refusal) ++ ", " ++ Db.why(refusal))
    case Done{_}:
      IO.print("not a database: opened")

def main() -> IO(Unit):
  do IO<Unit>:
    db : Db.Reply(Db.Db) <- Db.open("notes.db", 1000, upgrades(), queries())
    with(db)
    bad : Db.Reply(Db.Db) <- Db.open("other.db", 1000, upgrades(), queries())
    other(bad)
