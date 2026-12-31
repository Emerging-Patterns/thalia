# `omittable` columns in a real file: left out is NULL in its column, and NULL
# is read back as left out, or as null where the shape takes one. Run in an
# empty directory.
import Base
import ../main.bend as Db
import ./reasons.bend as Reasons

def schema() -> List<&2, List<&2, String>>:
  [["CREATE TABLE books (id INTEGER PRIMARY KEY, title TEXT NOT NULL, pages INT, due TEXT, tags TEXT)"]]

def book() -> Db.Shape():
  Db.record([
    Db.field("title", Db.text()),
    Db.omittable("pages", "", Db.whole()),
    Db.omittable("due", "", Db.nullable(Db.text())),
    Db.omittable("tags", "", Db.list(Db.text()))])

def add() -> Db.Query():
  Db.insert("books", book(), Db.nothing(), "")

def add_all() -> Db.Query():
  Db.insert_all("books", book(), "")

def every() -> Db.Query():
  Db.select(Nil{}, book(), "SELECT * FROM books ORDER BY id")

def bare() -> Db.Shape():
  Db.record([Db.field("nulls", Db.whole())])

def nulls() -> Db.Query():
  Db.select(Nil{}, bare(),
    "SELECT count(*) AS nulls FROM books WHERE pages IS NULL AND due IS NULL AND tags IS NULL")

def full() -> Db.Of(book()):
  Db.make(book())("title", "full", "pages", Some{412}, "due", Some{Some{"may"}}, "tags", Some{["x"]})

def empty() -> Db.Of(book()):
  Db.make(book())("title", "empty", "pages", None{}, "due", None{}, "tags", None{})

def told(+shape: Db.Shape(), says: String, r: Db.Reply(Db.Of(shape))) -> IO(Unit):
  match r:
    case Done{value}:
      IO.print(says ++ ": " ++ Db.print(shape, value))
    case Fail{+refusal}:
      IO.print(says ++ ": refused " ++ Reasons.reason(refusal) ++ ", " ++ Db.why(refusal))

def tell(+shape: Db.Shape(), says: String, act: IO(Db.Reply(Db.Of(shape)))) -> IO(Unit):
  IO.bind(Db.Reply(Db.Of(shape)), Unit, act, r => told(shape, says, r))

def with(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    tell(Db.whole(), "one left out", Db.write(U32, db, conn =>
      Db.run(add(), conn)("title", "one", "pages", None{}, "due", None{}, "tags", None{})))
    tell(Db.whole(), "two at once", Db.write(U32, db, conn =>
      Db.run(add_all(), conn)("rows", [full(), empty()])))
    tell(Db.list(book()), "every", Db.read(List<&2, Db.Of(book())>, db,
      conn => Db.all(every(), conn)))
    tell(Db.nullable(bare()), "all NULL", Db.read(Maybe<&2, Db.Of(bare())>, db,
      conn => Db.first(nulls(), conn)))

def opened(r: Db.Reply(Db.Db)) -> IO(Unit):
  match r:
    case Done{+db}:
      do IO<Unit>:
        with(db)
        _shut : Db.Reply(Unit) <- Db.close(db)
        return Unit{}
    case Fail{+refusal}:
      IO.print("refused " ++ Reasons.reason(refusal) ++ ", " ++ Db.why(refusal))

def main() -> IO(Unit):
  IO.bind(Db.Reply(Db.Db), Unit,
    Db.open("left.db", 1000, schema(), [add(), add_all(), every(), nulls()]),
    r => opened(r))
