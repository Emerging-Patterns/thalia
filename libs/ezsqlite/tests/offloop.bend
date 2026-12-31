# The binding's steps off the loop, asked for what they must not give while a
# step runs, and a program that ends in the middle of one. What is printed is in
# tests/offloop.txt. It uses the binding, not ezsqlite, whose steps would never
# let two ask at once.
import Base
import ../sqlite/sqlite.bend as Sql

def Res(-A: Type) -> Type:
  Result<&1, &1, U32 & String, A>

# a count that takes a second or so
def count(n: String) -> String:
  "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < " ++
    n ++ ") SELECT count(*) FROM c"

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

def number(says: String, got: Res(U32)) -> IO(Unit):
  match got:
    case Done{n}:
      IO.print(says ++ ": " ++ U32.show(n))
    case Fail{(code, why)}:
      IO.print(says ++ ": " ++ U32.show(code) ++ " " ++ why)

def told(says: String, act: IO(Res(Unit))) -> IO(Unit):
  IO.bind(Res(Unit), Unit, act, got => unit(says, got))

def stepped(says: String, statement: U32) -> IO(Unit):
  IO.bind(Res(Bool), Unit, Sql.stmt.step(statement), got => row(says, got))

def read(says: String, statement: U32) -> IO(Unit):
  IO.bind(Res(U32), Unit, Sql.stmt.column.int(statement, 0),
    got => number(says, got))

def prepared(db: U32, sql: String) -> IO(U32):
  IO.try(U32, Sql.stmt.prepare(db, sql))

# prepares, steps once and finalizes
def once(says: String, db: U32, sql: String) -> IO(Unit):
  do IO<Unit>:
    +statement : U32 <- prepared(db, sql)
    stepped(says, statement)
    told("  finalize", Sql.stmt.finalize(statement))

def answered(got: Maybe<&1, Res(Bool)>) -> IO(Unit):
  match got:
    case Some{got}:
      row("the step", got)
    case None{}:
      IO.print("no answer")

def answer(chan: Chan(Res(Bool))) -> IO(Unit):
  IO.bind(Maybe<&1, Res(Bool)>, Unit, Chan.recv(Res(Bool), chan),
    got => answered(got))

# while its step runs, a statement is out of reach and its database stays open
def meanwhile(+db: U32) -> IO(Unit):
  do IO<Unit>:
    +statement : U32 <- prepared(db, count("3000000"))
    +chan : Chan(Res(Bool)) <- IO.fork(Res(Bool), Sql.stmt.step(statement))
    IO.sleep(50)
    IO.print("while it runs")
    told("  finalize", Sql.stmt.finalize(statement))
    told("  reset", Sql.stmt.reset(statement))
    told("  bind", Sql.stmt.bind.null(statement, 1))
    stepped("  step", statement)
    read("  column", statement)
    told("  close", Sql.db.close(db))
    answer(chan)
    read("its number", statement)
    told("finalize", Sql.stmt.finalize(statement))

# the error text of a step, off the loop (not seen before) and on it
def errors(+db: U32) -> IO(Unit):
  do IO<Unit>:
    once("table", db, "CREATE TABLE t (x INT UNIQUE)")
    once("insert", db, "INSERT INTO t VALUES (1)")
    once("again", db, "INSERT INTO t VALUES (1) -- off the loop")
    once("insert", db, "INSERT INTO t VALUES (1)")

def main() -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- IO.try(U32, Sql.db.open("offloop.db"))
    errors(db)
    meanwhile(db)
    +long : U32 <- prepared(db, "INSERT INTO t " ++
      "WITH RECURSIVE c(x) AS (SELECT 2 UNION ALL SELECT x + 1 FROM c " ++
      "WHERE x < 3000000) SELECT x FROM c")
    IO.spawn(Res(Bool), Sql.stmt.step(long))
    IO.sleep(100)
    IO.print("the program ends in the middle of a write")
    IO.exit(0)
