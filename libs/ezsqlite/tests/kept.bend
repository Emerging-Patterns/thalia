# The statements that the binding keeps: which id the next use has, that
# nothing of a use stays behind, and what a kept statement does once the tables
# have changed. It uses the binding, whose statements ezsqlite keeps to itself.
import Base
import ../sqlite/sqlite.bend as Sql

def Res(-A: Type) -> Type:
  Result<&1, &1, U32 & String, A>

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

def shown(says: String, act: IO(Res(U32))) -> IO(Unit):
  IO.bind(Res(U32), Unit, act, got => number(says, got))

def stepped(says: String, statement: U32) -> IO(Unit):
  IO.bind(Res(Bool), Unit, Sql.stmt.step(statement), got => row(says, got))

def finalized(says: String, statement: U32) -> IO(Unit):
  told(says, Sql.stmt.finalize(statement))

def kept(db: U32, sql: String) -> IO(U32):
  IO.try(U32, Sql.stmt.prepare.kept(db, sql))

# runs a statement that is not kept
def run(db: U32, +sql: String) -> IO(Unit):
  do IO<Unit>:
    +statement : U32 <- IO.try(U32, Sql.stmt.prepare(db, sql))
    stepped(sql, statement)
    finalized("  finalize", statement)

# one id while it is put away and taken again, another while it is in use
def ids(+db: U32) -> IO(Unit):
  do IO<Unit>:
    +one : U32 <- kept(db, "SELECT ?")
    IO.print("kept: " ++ U32.show(one))
    told("bind", Sql.stmt.bind.text(one, 1, "left behind"))
    stepped("step", one)
    finalized("put away", one)
    stepped("step it then", one)
    finalized("put it away again", one)
    +two : U32 <- kept(db, "SELECT ?")
    IO.print("kept again: " ++ U32.show(two))
    +three : U32 <- kept(db, "SELECT ?")
    IO.print("while in use: " ++ U32.show(three))
    stepped("step", two)
    shown("the kind of what is bound", Sql.stmt.column.kind(two, 0))
    finalized("put away", two)
    finalized("finalize the other", three)

# another program's writes are not held up, and its changes are seen
def tables(+db: U32, +other: U32) -> IO(Unit):
  do IO<Unit>:
    run(db, "CREATE TABLE t (a INT, b INT)")
    run(db, "INSERT INTO t VALUES (1, 2), (3, 4)")
    +read : U32 <- kept(db, "SELECT [a] FROM (SELECT * FROM t)")
    stepped("a row is left", read)
    finalized("put away", read)
    run(other, "ALTER TABLE t ADD COLUMN c INT")
    +again : U32 <- kept(db, "SELECT [a] FROM (SELECT * FROM t)")
    stepped("after a new column", again)
    shown("  a", Sql.stmt.column.int(again, 0))
    finalized("put away", again)
    run(other, "ALTER TABLE t RENAME COLUMN a TO z")
    +gone : U32 <- kept(db, "SELECT [a] FROM (SELECT * FROM t)")
    stepped("after the column is gone", gone)
    finalized("put away", gone)

def read(+db: U32, +sql: String) -> IO(Unit):
  do IO<Unit>:
    +statement : U32 <- IO.try(U32, Sql.stmt.prepare(db, sql))
    stepped(sql, statement)
    shown("  is", Sql.stmt.column.int(statement, 0))
    finalized("  finalize", statement)

def used(+db: U32, +sql: String) -> IO(Unit):
  do IO<Unit>:
    +statement : U32 <- kept(db, sql)
    stepped(sql, statement)
    finalized("  put away", statement)

# a PRAGMA can do its work while it is prepared: SQLite prepares it again each
# time it runs, so a kept one does it again
def pragmas(+db: U32) -> IO(Unit):
  do IO<Unit>:
    used(db, "PRAGMA cache_size = 10")
    used(db, "PRAGMA cache_size = 20")
    used(db, "PRAGMA cache_size = 10")
    read(db, "PRAGMA cache_size")

def main() -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- IO.try(U32, Sql.db.open("kept.db"))
    +other : U32 <- IO.try(U32, Sql.db.open("kept.db"))
    run(db, "PRAGMA journal_mode = WAL")
    ids(db)
    tables(db, other)
    pragmas(db)
    told("close", Sql.db.close(db))
    told("close the other", Sql.db.close(other))
