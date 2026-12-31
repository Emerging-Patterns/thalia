# The WAL of a database whose readers never pause: it is emptied past 64 MiB,
# and a reading step that goes on, or another program's, only puts that off.
# Each write adds 4 MB. What is printed is in tests/wal.txt.
import Base
import ../main.bend as Db
import ../sqlite/sqlite.bend as Sql

def num() -> Db.Shape():
  Db.record([Db.field("n", Db.whole())])

def count() -> Db.Query():
  Db.select([], num(), "SELECT count(*) AS n FROM t")

def add() -> Db.Query():
  Db.change([], Db.nothing(),
    "INSERT OR REPLACE INTO t VALUES (1, randomblob(4000000))")

def counted(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.reading(List<&2, Db.Of(num())>, U32, Db.all(count(), conn),
    _rows => Done{1})

# a reading step that lasts a moment
def brief(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.read(U32, db, +conn => Db.then(U32, U32, counted(conn), _n =>
    IO.bind(Unit, Db.Reply(U32), IO.sleep(20), _u => counted(conn))))

def busy.on(
  seen: Poll<&1, &1, Maybe<&1, Unit>, Unit>,
  go: IO(Unit)
) -> IO(Unit):
  match seen:
    case Ready{_}:
      IO.pure(Unit, Unit{})
    case Wait{_}:
      go

# reading steps one after the other, until `stop` is closed
def busy(
  rounds: Nat,
  +db: Db.Db,
  +stop: Chan(Unit)
) -> IO(Unit):
  match rounds:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+more:
      do IO<Unit>:
        _r : Db.Reply(U32) <- brief(db)
        seen : Poll<&1, &1, Maybe<&1, Unit>, Unit> <-
          Chan.try_recv(Unit, stop, 1)
        busy.on(seen, busy(more, db, stop))

# a reading step that lasts longer
def long(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.read(U32, db, +conn => Db.then(U32, U32, counted(conn), _n =>
    IO.bind(Unit, Db.Reply(U32), IO.sleep(100), _u => counted(conn))))

# long reading steps one after the other, until `stop` is closed
def queued(rounds: Nat, +db: Db.Db, +stop: Chan(Unit)) -> IO(Unit):
  match rounds:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+more:
      do IO<Unit>:
        _r : Db.Reply(U32) <- long(db)
        seen : Poll<&1, &1, Maybe<&1, Unit>, Unit> <-
          Chan.try_recv(Unit, stop, 1)
        busy.on(seen, queued(more, db, stop))

def crowd(
  count: Nat,
  +db: Db.Db,
  +stop: Chan(Unit)
) -> IO(List<&1, Chan(Unit)>):
  match count:
    case 0n:
      IO.pure(List<&1, Chan(Unit)>, Nil{})
    case 1n+more:
      do IO<List<&1, Chan(Unit)>>:
        one : Chan(Unit) <- IO.fork(Unit, queued(100000n, db, stop))
        IO.sleep(7)
        rest : List<&1, Chan(Unit)> <- crowd(more, db, stop)
        return one <> rest

def joined(all: List<&1, Chan(Unit)>) -> IO(Unit):
  match all:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{one, more}:
      IO.bind(Maybe<&1, Unit>, Unit, Chan.recv(Unit, one), _u => joined(more))

def wrote(got: Db.Reply(U32)) -> IO(Unit):
  match got:
    case Done{_}:
      IO.pure(Unit, Unit{})
    case Fail{refusal}:
      IO.print("write: refused, " ++ Db.why(refusal))

# that many writes, and the longest the WAL got
def writes(
  count: Nat,
  +db: Db.Db,
  +other: U32,
  +most: U32
) -> IO(U32):
  match count:
    case 0n:
      IO.pure(U32, most)
    case 1n+more:
      do IO<U32>:
        got : Db.Reply(U32) <- Db.write(U32, db, conn => Db.run(add(), conn))
        wrote(got)
        size : U32 <- Sql.db.wal.size(other)
        writes(more, db, other, U32.max(most, size))

def check(says: String, holds: Bool) -> IO(Unit):
  match holds:
    case True{}:
      IO.print(says ++ ": yes")
    case False{}:
      IO.print(says ++ ": no")

# 100 MiB: the limit, what one write adds, and room
def bounded(size: U32) -> Bool:
  U32.is_lt(size, 104857600)

def said(sql: String, +db: U32) -> IO(Unit):
  do IO<Unit>:
    +statement : U32 <- IO.try(U32, Sql.stmt.prepare(db, sql))
    _row : Bool <- IO.try(Bool, Sql.stmt.step(statement))
    IO.try(Unit, Sql.stmt.finalize(statement))

# four reading loops that never pause, so that some step is always reading
def overlapping(+db: Db.Db, +other: U32) -> IO(Unit):
  do IO<Unit>:
    +stop : Chan(Unit) <- Chan.new(Unit, 1)
    +a : Chan(Unit) <- IO.fork(Unit, busy(100000n, db, stop))
    IO.sleep(5)
    +b : Chan(Unit) <- IO.fork(Unit, busy(100000n, db, stop))
    IO.sleep(5)
    +c : Chan(Unit) <- IO.fork(Unit, busy(100000n, db, stop))
    IO.sleep(5)
    +d : Chan(Unit) <- IO.fork(Unit, busy(100000n, db, stop))
    most : U32 <- writes(60n, db, other, 0)
    check("240 MB written beside readers, the WAL stayed short",
      bounded(most))
    Chan.close(Unit, stop)
    _a : Maybe<&1, Unit> <- Chan.recv(Unit, a)
    _b : Maybe<&1, Unit> <- Chan.recv(Unit, b)
    _c : Maybe<&1, Unit> <- Chan.recv(Unit, c)
    _d : Maybe<&1, Unit> <- Chan.recv(Unit, d)
    IO.print("readers done")

# many more reading steps than readers, so that some always wait for one
def crowded(+db: Db.Db, +other: U32) -> IO(Unit):
  do IO<Unit>:
    +stop : Chan(Unit) <- Chan.new(Unit, 1)
    all : List<&1, Chan(Unit)> <- crowd(32n, db, stop)
    most : U32 <- writes(60n, db, other, 0)
    check("beside a queue of reading steps, the WAL stayed short",
      bounded(most))
    Chan.close(Unit, stop)
    joined(all)

# holds its moment until it is told to go
def endless(+db: Db.Db, +go: Chan(Unit)) -> IO(Db.Reply(U32)):
  Db.read(U32, db, +conn => Db.then(U32, U32, counted(conn), _n =>
    IO.bind(Maybe<&1, Unit>, Db.Reply(U32), Chan.recv(Unit, go),
      _u => counted(conn))))

def stuck(+db: Db.Db, +other: U32) -> IO(Unit):
  do IO<Unit>:
    +go : Chan(Unit) <- Chan.new(Unit, 1)
    +held : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), endless(db, go))
    IO.sleep(20)
    most : U32 <- writes(24n, db, other, 0)
    check("beside a step that never ends, writes go on and the WAL grows",
      Bool.not(bounded(U32.add(most, 10000000))))
    _s : Result<&1, &1, Unit, Unit> <- Chan.send(Unit, go, Unit{})
    _got : Maybe<&1, Db.Reply(U32)> <- Chan.recv(Db.Reply(U32), held)
    +_more : U32 <- writes(8n, db, other, 0)
    size : U32 <- Sql.db.wal.size(other)
    check("once it has ended, the WAL is short again", U32.is_le(size, 67108864))

# another program's reading transaction is in the way, and nothing else
def another(+db: Db.Db, +other: U32) -> IO(Unit):
  do IO<Unit>:
    said("BEGIN", other)
    said("SELECT count(*) FROM t", other)
    most : U32 <- writes(24n, db, other, 0)
    check("beside another program's reading, writes go on and the WAL grows",
      Bool.not(bounded(U32.add(most, 10000000))))
    said("COMMIT", other)
    +_more : U32 <- writes(8n, db, other, 0)
    size : U32 <- Sql.db.wal.size(other)
    check("once it has ended, the WAL is short again", U32.is_le(size, 67108864))

def with(r: Db.Reply(Db.Db), +other: U32) -> IO(Unit):
  match r:
    case Done{+db}:
      do IO<Unit>:
        said("SELECT count(*) FROM t", other)
        overlapping(db, other)
        crowded(db, other)
        stuck(db, other)
        another(db, other)
        _c : Db.Reply(Unit) <- Db.close(db)
        IO.print("closed")
    case Fail{refusal}:
      IO.print("not open: " ++ Db.why(refusal))

def main() -> IO(Unit):
  do IO<Unit>:
    r : Db.Reply(Db.Db) <- Db.open("wal.db", 1000,
      [["CREATE TABLE t (id INTEGER PRIMARY KEY, b BLOB)"]], [count(), add()])
    other : U32 <- IO.try(U32, Sql.db.open("wal.db"))
    with(r, other)
