# `record.strict` in a real file: as a row, as what a query is given, and as
# JSON in a column. Run in an empty directory.
import Base
import ../main.bend as Db
import ./reasons.bend as Reasons

def schema() -> List<&2, List<&2, String>>:
  [["CREATE TABLE books (id INTEGER PRIMARY KEY, title TEXT NOT NULL, pages INT, cover TEXT)"]]

def cover() -> Db.Shape():
  Db.record.strict([Db.field("colour", Db.text())])

def book() -> Db.Shape():
  Db.record.strict([
    Db.field("title", Db.text()),
    Db.omittable("pages", "", Db.whole()),
    Db.omittable("cover", "", cover())])

def add() -> Db.Query():
  Db.insert("books", book(), book(), "")

def add_all() -> Db.Query():
  Db.insert_all("books", book(), "")

# `SELECT *` has the column `id` too, which the row doesn't declare
def every() -> Db.Query():
  Db.select(Nil{}, book(), "SELECT * FROM books ORDER BY id")

def with_cover() -> Db.Query():
  Db.select([Db.field("cover", cover())], book(), "SELECT * FROM books WHERE cover = :cover")

# a member in the column's JSON that the strict record has no field for
def spoil() -> Db.Query():
  Db.change(Nil{}, Db.nothing(), "UPDATE books SET cover = json_set(cover, '$.size', 3)")

def red() -> Db.Of(cover()):
  Db.make(cover())("colour", "red")

def full() -> Db.Of(book()):
  Db.make(book())("title", "full", "pages", Some{412}, "cover", Some{red()})

def empty() -> Db.Of(book()):
  Db.make(book())("title", "empty", "pages", None{}, "cover", None{})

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
    tell(Db.list(book()), "one", Db.write(List<&2, Db.Of(book())>, db, conn =>
      Db.all(add(), conn)("title", "one", "pages", None{}, "cover", None{})))
    tell(Db.whole(), "two at once", Db.write(U32, db, conn =>
      Db.run(add_all(), conn)("rows", [full(), empty()])))
    tell(Db.list(book()), "every", Db.read(List<&2, Db.Of(book())>, db,
      conn => Db.all(every(), conn)))
    tell(Db.list(book()), "with a red cover", Db.read(List<&2, Db.Of(book())>, db,
      conn => Db.all(with_cover(), conn)("cover", red())))
    tell(Db.whole(), "spoiled", Db.write(U32, db, conn => Db.run(spoil(), conn)))
    tell(Db.list(book()), "every, spoiled", Db.read(List<&2, Db.Of(book())>, db,
      conn => Db.all(every(), conn)))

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
    Db.open("strict.db", 1000, schema(), [add(), add_all(), every(), with_cover(), spoil()]),
    r => opened(r))
