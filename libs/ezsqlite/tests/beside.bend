# A program may import bend-kit-sqlite as well, as for blobs, which ezsqlite
# has none of. Both C files are then in one: each effect has to reach its own,
# and neither may take the other's database. What is printed is in
# tests/beside.txt.
import Base
import bend-kit-sqlite@0.1.2.0/sqlite.bend as Up
import ../main.bend as Db
import ../sqlite/sqlite.bend as Own

def num() -> Db.Shape():
  Db.record([Db.field("n", Db.whole())])

def seven() -> Db.Query():
  Db.select([], num(), "SELECT 7 AS n")

def first(rows: List<&2, Db.Of(num())>) -> U32:
  match rows:
    case Nil{}:
      0
    case Con{row, _}:
      Db.at(num(), "n", row)

def said(got: Db.Reply(U32)) -> IO(Unit):
  match got:
    case Done{n}:
      IO.print("ezsqlite: " ++ U32.show(n))
    case Fail{refusal}:
      IO.print("ezsqlite refused: " ++ Db.why(refusal))

def ours(+db: Db.Db) -> IO(Unit):
  IO.bind(Db.Reply(U32), Unit, Db.read(U32, db, conn =>
    Db.reading(List<&2, Db.Of(num())>, U32, Db.all(seven(), conn),
      rows => Done{first(rows)})), got => said(got))

def tried(says: String, got: Result<&1, &1, U32 & String, U32>) -> IO(Unit):
  match got:
    case Done{_}:
      IO.print(says ++ ": taken")
    case Fail{(code, why)}:
      IO.print(says ++ ": " ++ U32.show(code) ++ " " ++ why)

def told(says: String, act: IO(Result<&1, &1, U32 & String, U32>)) -> IO(Unit):
  IO.bind(Result<&1, &1, U32 & String, U32>, Unit, act,
    got => tried(says, got))

# each of the other's effects, on its own database, then on ezsqlite's
def theirs(+connection: U32) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- IO.try(U32, Up.db.open("theirs.db"))
    +s : U32 <- IO.try(U32, Up.stmt.prepare(db, "SELECT ?, ?"))
    IO.try(Unit, Up.stmt.bind.int(s, 1, 42))
    IO.try(Unit, Up.stmt.bind.text(s, 2, "text"))
    _row : Bool <- IO.try(Bool, Up.stmt.step(s))
    n : U32 <- IO.try(U32, Up.stmt.column.int(s, 0))
    txt : String <- IO.try(String, Up.stmt.column.text(s, 1))
    IO.print("bend-kit-sqlite: " ++ U32.show(n) ++ " " ++ txt)
    IO.try(Unit, Up.stmt.reset(s))
    _off : Bool <- IO.try(Bool, Up.stmt.step.off(s))
    m : U32 <- IO.try(U32, Up.stmt.column.int(s, 0))
    IO.print("bend-kit-sqlite, off the event loop: " ++ U32.show(m))
    IO.try(Unit, Up.stmt.reset(s))
    IO.try(Unit, Up.stmt.finalize(s))
    told("bend-kit-sqlite, ezsqlite's database",
      Up.stmt.prepare(connection, "SELECT 1"))
    told("ezsqlite's binding, bend-kit-sqlite's database",
      Own.stmt.prepare(db, "SELECT 1"))
    IO.try(Unit, Up.db.close(db))

def handle(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.Conn{handle, _} = conn
  IO.pure(Db.Reply(U32), Done{handle})

def connection(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.read(U32, db, conn => handle(conn))

def with(+db: Db.Db, got: Db.Reply(U32)) -> IO(Unit):
  match got:
    case Done{id}:
      do IO<Unit>:
        ours(db)
        theirs(id)
        ours(db)
    case Fail{refusal}:
      IO.print("no connection: " ++ Db.why(refusal))

def opened(r: Db.Reply(Db.Db)) -> IO(Unit):
  match r:
    case Done{+db}:
      IO.bind(Db.Reply(U32), Unit, connection(db), got => with(db, got))
    case Fail{refusal}:
      IO.print("not open: " ++ Db.why(refusal))

def main() -> IO(Unit):
  IO.bind(Db.Reply(Db.Db), Unit, Db.open("ours.db", 1000, Nil{}, [seven()]),
    r => opened(r))
