# examples/demo: a table of notes in a file, from an empty one on. It opens the
# file, brings it up to its upgrades, writes, reads and is refused.
#
#   demo [FILE]    the database, demo.db when it is absent
import Base
import ../../main.bend as Db

# --- the database ---

# what a file goes through, each once: a table, and a column it got later
def upgrades() -> List<&2, List<&2, String>>:
  [["CREATE TABLE notes (id INTEGER PRIMARY KEY, text TEXT NOT NULL UNIQUE)"],
    ["ALTER TABLE notes ADD COLUMN done INT NOT NULL DEFAULT 0"]]

# --- a row and the queries ---

# a note
def note() -> Db.Shape():
  Db.named("Note", Db.record([
    Db.field("id", Db.whole()),
    Db.field("text", Db.text()),
    Db.field("done", Db.flag())]))

# the notes that are done, or those that aren't, or all
def by_done() -> Db.Query():
  Db.select([Db.field("done", Db.nullable(Db.flag()))], note(),
    "SELECT * FROM notes WHERE done = coalesce(:done, done) ORDER BY id")

# a new note, which gives its row
def add() -> Db.Query():
  Db.insert("notes", Db.only(note(), ["text"]), note(), "")

# one more note is done
def finish() -> Db.Query():
  Db.change([Db.field("id", Db.whole())], Db.nothing(),
    "UPDATE notes SET done = 1 WHERE id = :id AND NOT done")

# --- steps ---

# the notes, as `by_done` has them
def notes(
  +db: Db.Db,
  +done: Maybe<&2, Bool>
) -> IO(Db.Reply(List<&2, Db.Of(note())>)):
  Db.read(List<&2, Db.Of(note())>, db, conn =>
    Db.all(by_done(), conn)("done", done))

# two notes, or none when there is one of either text
def both(
  +db: Db.Db,
  +one: String,
  +two: String
) -> IO(Db.Reply(List<&2, Db.Of(note())>)):
  Db.write(List<&2, Db.Of(note())>, db, +conn =>
    Db.then(List<&2, Db.Of(note())>, List<&2, Db.Of(note())>,
      Db.all(add(), conn)("text", one),
      _first => Db.all(add(), conn)("text", two)))

# --- what it says ---

# an answer in JSON, or why there is none
def said(+shape: Db.Shape(), answer: Db.Reply(Db.Of(shape))) -> String:
  match answer:
    case Done{value}:
      Db.print(shape, value)
    case Fail{refusal}:
      "refused: " ++ Db.why(refusal)

# runs a step and says its answer
def tell(
  what: String,
  +shape: Db.Shape(),
  act: IO(Db.Reply(Db.Of(shape)))
) -> IO(Unit):
  IO.bind(Db.Reply(Db.Of(shape)), Unit, act,
    answer => IO.print(what ++ ": " ++ said(shape, answer)))

# everything, one after the other
def with(opened: Db.Reply(Db.Db)) -> IO(Unit):
  match opened:
    case Fail{refusal}:
      IO.die(Unit, 1, "not open: " ++ Db.why(refusal))
    case Done{+db}:
      do IO<Unit>:
        tell("two notes, the second is", Db.list(note()), both(db, "one", "two"))
        tell("two more, one of them there", Db.list(note()),
          both(db, "three", "one"))
        tell("one is done", Db.whole(),
          Db.write(U32, db, conn => Db.run(finish(), conn)("id", 1)))
        tell("not done", Db.list(note()), notes(db, Some{False{}}))
        tell("all", Db.list(note()), notes(db, None{}))
        _shut : Db.Reply(Unit) <- Db.close(db)
        return Unit{}

# the file to open
def file(args: List<String>) -> String:
  match args:
    case _prog <> given <> _more:
      given
    case _:
      "demo.db"

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    db : Db.Reply(Db.Db) <- Db.open(file(args), 1000, upgrades(),
      [by_done(), add(), finish()])
    with(db)
