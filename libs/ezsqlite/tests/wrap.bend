# The binding's ids at the end of their range, which tests/wrap.sh sets: which
# ids are given out, and that one in use is not. It uses the binding, whose ids
# ezsqlite keeps to itself.
import Base
import ../sqlite/sqlite.bend as Sql

def Res(-A: Type) -> Type:
  Result<&1, &1, U32 & String, A>

def number(says: String, got: Res(U32)) -> IO(U32):
  match got:
    case Done{+n}:
      IO.bind(Unit, U32, IO.print(says ++ ": " ++ U32.show(n)),
        _u => IO.pure(U32, n))
    case Fail{(code, why)}:
      IO.bind(Unit, U32, IO.print(says ++ ": " ++ U32.show(code) ++ " " ++ why),
        _u => IO.pure(U32, 0))

def unit(says: String, got: Res(Unit)) -> IO(Unit):
  match got:
    case Done{_}:
      IO.print(says ++ ": done")
    case Fail{(code, why)}:
      IO.print(says ++ ": " ++ U32.show(code) ++ " " ++ why)

def row(says: String, got: Res(Bool)) -> IO(Unit):
  match got:
    case Done{True{}}:
      IO.print(says ++ ": a row")
    case Done{False{}}:
      IO.print(says ++ ": no row")
    case Fail{(code, why)}:
      IO.print(says ++ ": " ++ U32.show(code) ++ " " ++ why)

def opened(says: String) -> IO(U32):
  IO.bind(Res(U32), U32, Sql.db.open(":memory:"), got => number(says, got))

def prepared(says: String, db: U32, sql: String) -> IO(U32):
  IO.bind(Res(U32), U32, Sql.stmt.prepare(db, sql), got => number(says, got))

def one(says: String, db: U32) -> IO(U32):
  prepared(says, db, "SELECT 1")

def finalized(says: String, statement: U32) -> IO(Unit):
  IO.bind(Res(Unit), Unit, Sql.stmt.finalize(statement),
    got => unit(says, got))

def closed(says: String, db: U32) -> IO(Unit):
  IO.bind(Res(Unit), Unit, Sql.db.close(db), got => unit(says, got))

def read(says: String, statement: U32) -> IO(Unit):
  IO.bind(Res(U32), Unit, Sql.stmt.column.int(statement, 0), got =>
    IO.bind(U32, Unit, number(says, got), _n => IO.pure(Unit, Unit{})))

def answered(got: Maybe<&1, Res(Bool)>) -> IO(Unit):
  match got:
    case Some{got}:
      row("the step", got)
    case None{}:
      IO.print("no answer")

def answer(chan: Chan(Res(Bool))) -> IO(Unit):
  IO.bind(Maybe<&1, Res(Bool)>, Unit, Chan.recv(Res(Bool), chan),
    got => answered(got))

def databases() -> IO(U32):
  do IO<U32>:
    +a : U32 <- opened("database")
    +b : U32 <- opened("database")
    _c : U32 <- opened("database")
    closed("close the second", b)
    closed("close it again", b)
    _d : U32 <- opened("database")
    return a

# a statement whose step runs off the loop keeps its id while the others go round
def statements(+db: U32) -> IO(Unit):
  do IO<Unit>:
    +long : U32 <- prepared("a long one", db,
      "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c " ++
      "WHERE x < 3000000) SELECT count(*) FROM c")
    +chan : Chan(Res(Bool)) <- IO.fork(Res(Bool), Sql.stmt.step(long))
    IO.sleep(50)
    +two : U32 <- one("statement", db)
    +three : U32 <- one("statement", db)
    _four : U32 <- one("statement", db)
    finalized("finalize the second", two)
    finalized("finalize it again", two)
    finalized("finalize the third", three)
    _e : U32 <- one("statement", db)
    _f : U32 <- one("statement", db)
    _g : U32 <- one("statement", db)
    answer(chan)
    read("the long one says", long)
    finalized("finalize the long one", long)
    _h : U32 <- one("statement", db)
    return Unit{}

def main() -> IO(Unit):
  IO.bind(U32, Unit, databases(), db => statements(db))
