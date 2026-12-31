# Marked and plain steps, and `close`, that arrive while the WAL is emptied; and
# a marked step that finds the database busy. What is printed is in
# tests/emptying.txt.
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

def small() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT OR REPLACE INTO t VALUES (2, x'00')")

def alone() -> Db.Query():
  Db.change([], Db.nothing(), "PRAGMA locking_mode = EXCLUSIVE")

def shared() -> Db.Query():
  Db.change([], Db.nothing(), "PRAGMA locking_mode = NORMAL")

def counted(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.reading(List<&2, Db.Of(num())>, U32, Db.all(count(), conn),
    _rows => Done{1})

def said(says: String, got: Db.Reply(U32)) -> IO(Unit):
  match got:
    case Done{_}:
      IO.print(says ++ ": done")
    case Fail{refusal}:
      IO.print(says ++ ": refused, " ++ Db.why(refusal))

def told(says: String, step: IO(Db.Reply(U32))) -> IO(Unit):
  IO.bind(Db.Reply(U32), Unit, step, got => said(says, got))

def heard(says: String, got: Maybe<&1, Db.Reply(U32)>) -> IO(Unit):
  match got:
    case Some{got}:
      said(says, got)
    case None{}:
      IO.print("no answer")

def answer(says: String, chan: Chan(Db.Reply(U32))) -> IO(Unit):
  IO.bind(Maybe<&1, Db.Reply(U32)>, Unit, Chan.recv(Db.Reply(U32), chan),
    got => heard(says, got))

def yes(says: String, holds: Bool) -> IO(Unit):
  match holds:
    case True{}:
      IO.print(says ++ ": yes")
    case False{}:
      IO.print(says ++ ": no")

def still(
  says: String,
  got: Poll<&1, &1, Maybe<&1, Db.Reply(U32)>, Unit>
) -> IO(Unit):
  match got:
    case Ready{_}:
      IO.print(says ++ ": has run")
    case Wait{_}:
      IO.print(says ++ ": waits")

def waits(says: String, chan: Chan(Db.Reply(U32))) -> IO(Unit):
  IO.bind(Poll<&1, &1, Maybe<&1, Db.Reply(U32)>, Unit>, Unit,
    Chan.try_recv(Db.Reply(U32), chan, 30), got => still(says, got))

# --- the steps ---

# a step that stays until it is let go
def held(+db: Db.Db, +go: Chan(Unit)) -> IO(Db.Reply(U32)):
  Db.read(U32, db, +conn => Db.then(U32, U32, counted(conn), _n =>
    IO.bind(Maybe<&1, Unit>, Db.Reply(U32), Chan.recv(Unit, go),
      _u => counted(conn))))

def release(+go: Chan(Unit)) -> IO(Unit):
  IO.bind(Result<&1, &1, Unit, Unit>, Unit, Chan.send(Unit, go, Unit{}),
    _s => IO.pure(Unit, Unit{}))

# refused unless it runs once the WAL has been emptied
def checked(short: Bool, conn: Db.Conn) -> IO(Db.Reply(U32)):
  match short:
    case True{}:
      counted(conn)
    case False{}:
      IO.pure(Db.Reply(U32), Db.refuse(U32, "the WAL was not emptied yet"))

def emptied(+other: U32, conn: Db.Conn) -> IO(Db.Reply(U32)):
  IO.bind(U32, Db.Reply(U32), Sql.db.wal.size(other),
    size => checked(U32.is_lt(size, 67108864), conn))

def marked(+db: Db.Db, +other: U32) -> IO(Chan(Db.Reply(U32))):
  IO.fork(Db.Reply(U32),
    Db.read_slow(U32, db, conn => emptied(other, conn)))

def plain(+db: Db.Db, +other: U32) -> IO(Chan(Db.Reply(U32))):
  IO.fork(Db.Reply(U32), Db.read(U32, db, conn => emptied(other, conn)))

def write(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.write(U32, db, conn => Db.run(small(), conn))

def wrote(got: Db.Reply(U32), go: IO(Unit)) -> IO(Unit):
  match got:
    case Done{_}:
      go
    case Fail{refusal}:
      IO.print("write: refused, " ++ Db.why(refusal))

def grown(full: Bool, go: IO(Unit)) -> IO(Unit):
  match full:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      go

# writes until the WAL is at its limit: the last of them sets the emptying off
def grow(tries: Nat, +db: Db.Db, +other: U32) -> IO(Unit):
  match tries:
    case 0n:
      IO.print("the WAL never got to its limit")
    case 1n+more:
      do IO<Unit>:
        got : Db.Reply(U32) <- Db.write(U32, db, conn => Db.run(add(), conn))
        +size : U32 <- Sql.db.wal.size(other)
        wrote(got, grown(U32.is_ge(size, 67108864), grow(more, db, other)))

# --- while it is emptied ---

def closed(got: Db.Reply(Unit)) -> IO(Unit):
  match got:
    case Done{_}:
      IO.print("close: done")
    case Fail{refusal}:
      IO.print("close: refused, " ++ Db.why(refusal))

def ended(got: Maybe<&1, Db.Reply(Unit)>, closing: Bool) -> IO(Unit):
  match got closing:
    case Some{got} True{}:
      closed(got)
    case Some{_} False{}:
      IO.print("close: not asked")
    case None{} _:
      IO.print("no answer")

# with `closing`, a close is asked while the emptying waits
def shut(closing: Bool, +db: Db.Db) -> IO(Chan(Db.Reply(Unit))):
  match closing:
    case True{}:
      IO.fork(Db.Reply(Unit), Db.close(db))
    case False{}:
      IO.fork(Db.Reply(Unit), IO.pure(Db.Reply(Unit), Done{Unit{}}))

def crowd(
  count: Nat,
  +db: Db.Db,
  +other: U32
) -> IO(List<&1, Chan(Db.Reply(U32))>):
  match count:
    case 0n:
      IO.pure(List<&1, Chan(Db.Reply(U32))>, Nil{})
    case 1n+count:
      do IO<List<&1, Chan(Db.Reply(U32))>>:
        one : Chan(Db.Reply(U32)) <- plain(db, other)
        rest : List<&1, Chan(Db.Reply(U32))> <- crowd(count, db, other)
        return one <> rest

def answers(+says: String, all: List<&1, Chan(Db.Reply(U32))>) -> IO(Unit):
  match all:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{one, more}:
      IO.bind(Unit, Unit, answer(says, one), _u => answers(says, more))

# both readers are held while two steps come to wait for them; then the WAL
# fills, its emptying waits for the readers, and more steps come
def while.emptied(+closing: Bool, +db: Db.Db, +other: U32) -> IO(Unit):
  do IO<Unit>:
    +first : Chan(Unit) <- Chan.new(Unit, 1)
    +second : Chan(Unit) <- Chan.new(Unit, 1)
    +one : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), held(db, first))
    +two : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), held(db, second))
    IO.sleep(30)
    +m1 : Chan(Db.Reply(U32)) <- marked(db, other)
    +p1 : Chan(Db.Reply(U32)) <- plain(db, other)
    more : List<&1, Chan(Db.Reply(U32))> <- crowd(8n, db, other)
    IO.sleep(30)
    grow(40n, db, other)
    IO.sleep(30)
    +m2 : Chan(Db.Reply(U32)) <- marked(db, other)
    +p2 : Chan(Db.Reply(U32)) <- plain(db, other)
    +w : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), write(db))
    IO.sleep(30)
    +over : Chan(Db.Reply(Unit)) <- shut(closing, db)
    release(first)
    waits("marked, waiting before the emptying", m1)
    waits("plain, waiting before the emptying", p1)
    release(second)
    answer("held", one)
    answer("held", two)
    answer("marked, waiting before the emptying", m1)
    answer("plain, waiting before the emptying", p1)
    answers("plain, waiting before the emptying", more)
    answer("marked, asked while it emptied", m2)
    answer("plain, asked while it emptied", p2)
    answer("write, asked while it emptied", w)
    got : Maybe<&1, Db.Reply(Unit)> <- Chan.recv(Db.Reply(Unit), over)
    ended(got, closing)
    told("marked after", Db.read_slow(U32, db, conn => counted(conn)))

def one.done(got: Maybe<&1, Db.Reply(U32)>) -> U32:
  match got:
    case Some{Done{_}}:
      1
    case _:
      0

# how many of them ran
def ran(all: List<&1, Chan(Db.Reply(U32))>) -> IO(U32):
  match all:
    case Nil{}:
      IO.pure(U32, 0)
    case Con{one, more}:
      do IO<U32>:
        got : Maybe<&1, Db.Reply(U32)> <- Chan.recv(Db.Reply(U32), one)
        rest : U32 <- ran(more)
        return U32.add(one.done(got), rest)

# one reader, held while steps come to wait for it; the WAL fills, and only a
# close is asked: those that stood aside at the gate are not refused. There are
# many more of them than the 64 turns that the event loop takes between two
# looks at its timers, so one that needed a timer to stay ahead of `close`
# would not
def close.behind(+db: Db.Db, +other: U32) -> IO(Unit):
  do IO<Unit>:
    +first : Chan(Unit) <- Chan.new(Unit, 1)
    +one : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), held(db, first))
    IO.sleep(30)
    more : List<&1, Chan(Db.Reply(U32))> <- crowd(200n, db, other)
    IO.sleep(30)
    grow(40n, db, other)
    IO.sleep(30)
    +over : Chan(Db.Reply(Unit)) <- shut(True{}, db)
    release(first)
    answer("held", one)
    done : U32 <- ran(more)
    IO.print("plain, standing aside: " ++ U32.show(done) ++ " done")
    got : Maybe<&1, Db.Reply(Unit)> <- Chan.recv(Db.Reply(Unit), over)
    ended(got, True{})

# --- a busy database ---

def given.back(
  got: Poll<&1, &1, Maybe<&1, Unit>, Unit>,
  +turns: Chan(Unit)
) -> IO(Unit):
  match got:
    case Ready{Some{_}}:
      IO.bind(Result<&1, &1, Unit, Unit>, Unit, Chan.send(Unit, turns, Unit{}),
        _s => IO.print("the marked turn is free: yes"))
    case _:
      IO.print("the marked turn is free: no")

def free(db: Db.Db) -> IO(Unit):
  Db.Db{_, _, _, _, _, _, _, _, +slow} = db
  IO.bind(Poll<&1, &1, Maybe<&1, Unit>, Unit>, Unit,
    Chan.try_recv(Unit, slow, 0), got => given.back(got, slow))

def slowly(+db: Db.Db) -> IO(Chan(Db.Reply(U32))):
  IO.fork(Db.Reply(U32), Db.read_slow(U32, db, conn => counted(conn)))

# the writer keeps the database to itself, so the readers find it busy
def busy(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    told("writer keeps it", Db.write(U32, db, conn => Db.run(alone(), conn)))
    told("a write", write(db))
    +a : Chan(Db.Reply(U32)) <- slowly(db)
    +b : Chan(Db.Reply(U32)) <- slowly(db)
    +c : Chan(Db.Reply(U32)) <- slowly(db)
    answer("marked, busy", a)
    answer("marked, busy", b)
    answer("marked, busy", c)
    free(db)
    told("writer lets it go",
      Db.write(U32, db, conn => Db.run(shared(), conn)))
    told("a write", write(db))
    told("marked, after", Db.read_slow(U32, db, conn => counted(conn)))
    free(db)

# --- the databases ---

def queries() -> List<&2, Db.Query()>:
  [count(), add(), small(), alone(), shared()]

def upgrades() -> List<&2, List<&2, String>>:
  [["CREATE TABLE t (id INTEGER PRIMARY KEY, b BLOB)"]]

def with(r: Db.Reply(Db.Db), +other: U32, closing: Bool) -> IO(Unit):
  match r:
    case Done{+db}:
      while.emptied(closing, db, other)
    case Fail{refusal}:
      IO.print("not open: " ++ Db.why(refusal))

# a connection says where its WAL is only once it has read
def said.sql(sql: String, +other: U32) -> IO(Unit):
  do IO<Unit>:
    +statement : U32 <- IO.try(U32, Sql.stmt.prepare(other, sql))
    _row : Bool <- IO.try(Bool, Sql.stmt.step(statement))
    IO.try(Unit, Sql.stmt.finalize(statement))

def scene(says: String, closing: Bool, +path: String) -> IO(Unit):
  do IO<Unit>:
    IO.print("-- " ++ says)
    r : Db.Reply(Db.Db) <- Db.open(path, 5000, upgrades(), queries())
    +other : U32 <- IO.try(U32, Sql.db.open(path))
    said.sql("SELECT count(*) FROM t", other)
    with(r, other, closing)

def with.behind(r: Db.Reply(Db.Db), +other: U32) -> IO(Unit):
  match r:
    case Done{+db}:
      close.behind(db, other)
    case Fail{refusal}:
      IO.print("not open: " ++ Db.why(refusal))

def behind() -> IO(Unit):
  do IO<Unit>:
    IO.print("-- close behind steps that stood aside")
    r : Db.Reply(Db.Db) <- Db.open_with(1, "behind.db", 5000, upgrades(),
      queries())
    +other : U32 <- IO.try(U32, Sql.db.open("behind.db"))
    said.sql("SELECT count(*) FROM t", other)
    with.behind(r, other)

def with.busy(r: Db.Reply(Db.Db)) -> IO(Unit):
  match r:
    case Done{+db}:
      busy(db)
    case Fail{refusal}:
      IO.print("not open: " ++ Db.why(refusal))

def main() -> IO(Unit):
  do IO<Unit>:
    scene("steps while the WAL is emptied", False{}, "one.db")
    scene("close while the WAL is emptied", True{}, "two.db")
    behind()
    IO.print("-- a busy database")
    r : Db.Reply(Db.Db) <- Db.open("busy.db", 200, upgrades(), queries())
    with.busy(r)
