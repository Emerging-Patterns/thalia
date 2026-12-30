# 100 queries in one list: `open` looks at each. A list of more than 41 didn't
# build when the parts of a query were each kept apart (src/query.bend).
import Base
import ../main.bend as Db

# a note
def note() -> Db.Shape():
  Db.named("Note", Db.record([Db.field("id", Db.whole()),
    Db.field("text", Db.text())]))

# every note
def one() -> Db.Query():
  Db.select([], note(), "SELECT id, text FROM notes")

# every query
def queries() -> List<&2, Db.Query()>:
  [one(), one(), one(), one(), one(), one(), one(), one(), one(), one(),
    one(), one(), one(), one(), one(), one(), one(), one(), one(), one(),
    one(), one(), one(), one(), one(), one(), one(), one(), one(), one(),
    one(), one(), one(), one(), one(), one(), one(), one(), one(), one(),
    one(), one(), one(), one(), one(), one(), one(), one(), one(), one(),
    one(), one(), one(), one(), one(), one(), one(), one(), one(), one(),
    one(), one(), one(), one(), one(), one(), one(), one(), one(), one(),
    one(), one(), one(), one(), one(), one(), one(), one(), one(), one(),
    one(), one(), one(), one(), one(), one(), one(), one(), one(), one(),
    one(), one(), one(), one(), one(), one(), one(), one(), one(), one()]

# that the database opened, or why not
def done(opened: Db.Reply(Db.Db)) -> IO(Unit):
  match opened:
    case Fail{refusal}:
      IO.print(Db.why(refusal))
    case Done{_}:
      IO.print("open with " ++ Nat.show(List.length(&2, Db.Query(), queries()))
        ++ " queries")

# opens a database in memory
@unsafe def main() -> IO(Unit):
  do IO<Unit>:
    opened : Db.Reply(Db.Db) <- Db.open(":memory:", 1000,
      [["CREATE TABLE notes (id INTEGER PRIMARY KEY, text TEXT NOT NULL)"]],
      queries())
    done(opened)
