# The turns of the steps that `read_slow` marks: how many run at once and in
# what order, that a reader is left to the other steps, that every ending gives
# the turn back, that a step inside a step waits for none, and what `close` does
# while marked steps wait. What is printed is in tests/turns.txt.
import Base
import ../main.bend as Db

def upgrades() -> List<&2, List<&2, String>>:
  [["CREATE TABLE t (n INT NOT NULL)", "INSERT INTO t VALUES (1)"]]

def num() -> Db.Shape():
  Db.record([Db.field("n", Db.whole())])

def count() -> Db.Query():
  Db.select([], num(), "SELECT count(*) AS n FROM t")

def add() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT INTO t VALUES (1)")

# one that SQLite gives up on while it runs
def broken() -> Db.Query():
  Db.select([], num(), "SELECT abs(-9223372036854775807 - n) AS n FROM t")

def added(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.run(add(), conn)

def first(rows: List<&2, Db.Of(num())>) -> U32:
  match rows:
    case Nil{}:
      0
    case Con{row, _}:
      Db.at(num(), "n", row)

def counted(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.reading(List<&2, Db.Of(num())>, U32, Db.all(count(), conn),
    rows => Done{first(rows)})

def failed(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.reading(List<&2, Db.Of(num())>, U32, Db.all(broken(), conn),
    rows => Done{first(rows)})

def said(says: String, got: Db.Reply(U32)) -> IO(Unit):
  match got:
    case Done{n}:
      IO.print(says ++ ": " ++ U32.show(n))
    case Fail{refusal}:
      IO.print(says ++ ": refused, " ++ Db.why(refusal))

def told(says: String, step: IO(Db.Reply(U32))) -> IO(Unit):
  IO.bind(Db.Reply(U32), Unit, step, got => said(says, got))

def closed(says: String, got: Db.Reply(Unit)) -> IO(Unit):
  match got:
    case Done{_}:
      IO.print(says ++ ": done")
    case Fail{refusal}:
      IO.print(says ++ ": refused, " ++ Db.why(refusal))

def shut(says: String, db: Db.Db) -> IO(Unit):
  IO.bind(Db.Reply(Unit), Unit, Db.close(db), got => closed(says, got))

# --- a number that steps share ---

def put(+cell: Chan(U32), n: U32) -> IO(Unit):
  IO.bind(Result<&1, &1, U32, Unit>, Unit, Chan.send(U32, cell, n),
    _s => IO.pure(Unit, Unit{}))

def cell(n: U32) -> IO(Chan(U32)):
  do IO<Chan(U32)>:
    +made : Chan(U32) <- Chan.new(U32, 1)
    put(made, n)
    return made

def value(got: Maybe<&1, U32>) -> U32:
  match got:
    case Some{n}:
      n
    case None{}:
      0

def take(+cell: Chan(U32)) -> IO(U32):
  IO.bind(Maybe<&1, U32>, U32, Chan.recv(U32, cell),
    got => IO.pure(U32, value(got)))

def peek(+cell: Chan(U32)) -> IO(U32):
  do IO<U32>:
    +n : U32 <- take(cell)
    put(cell, n)
    return n

# adds one, and answers what it then is
def up(+cell: Chan(U32)) -> IO(U32):
  do IO<U32>:
    n : U32 <- take(cell)
    +more : U32 = U32.add(n, 1)
    put(cell, more)
    return more

def down(+cell: Chan(U32)) -> IO(Unit):
  do IO<Unit>:
    n : U32 <- take(cell)
    put(cell, U32.sub(n, 1))

def raise(+cell: Chan(U32), n: U32) -> IO(Unit):
  do IO<Unit>:
    had : U32 <- take(cell)
    put(cell, U32.max(had, n))

# a step that takes a while, and counts itself in and out
def busy(+now: Chan(U32), +most: Chan(U32), conn: Db.Conn) -> IO(Db.Reply(U32)):
  do IO<Db.Reply(U32)>:
    n : U32 <- up(now)
    raise(most, n)
    IO.sleep(20)
    got : Db.Reply(U32) <- counted(conn)
    down(now)
    return got

# --- many at once ---

def good(got: Db.Reply(U32)) -> U32:
  match got:
    case Done{_}:
      1
    case Fail{_}:
      0

def goods(got: Maybe<&1, Db.Reply(U32)>) -> U32:
  match got:
    case Some{got}:
      good(got)
    case None{}:
      0

# how many of these answered, once all have
def collect(
  waiting: List<&1, Chan(Db.Reply(U32))>,
  done: U32
) -> IO(U32):
  match waiting:
    case Nil{}:
      IO.pure(U32, done)
    case Con{chan, more}:
      IO.bind(Maybe<&1, Db.Reply(U32)>, U32, Chan.recv(Db.Reply(U32), chan),
        got => collect(more, U32.add(done, goods(got))))

# --- how many at once ---

def forks(
  count: Nat,
  +db: Db.Db,
  +now: Chan(U32),
  +most: Chan(U32),
  had: List<&1, Chan(Db.Reply(U32))>
) -> IO(U32):
  match count:
    case 0n:
      collect(had, 0)
    case 1n+count:
      IO.bind(Chan(Db.Reply(U32)), U32, IO.fork(Db.Reply(U32),
        Db.read_slow(U32, db, conn => busy(now, most, conn))),
        chan => forks(count, db, now, most, chan <> had))

def got.one(got: Poll<&1, &1, Maybe<&1, Unit>, Unit>) -> Bool:
  match got:
    case Ready{Some{_}}:
      True{}
    case _:
      False{}

# gives back what it took, after `go`
def returned(
  had: Bool,
  +turns: Chan(Unit),
  go: IO(Nat)
) -> IO(Nat):
  match had:
    case False{}:
      IO.pure(Nat, 0n)
    case True{}:
      IO.bind(Nat, Nat, go, more =>
        IO.bind(Result<&1, &1, Unit, Unit>, Nat,
          Chan.send(Unit, turns, Unit{}), _s => IO.pure(Nat, 1n+more)))

# how many of the database's turns are free: each is taken and then given back
def free(tries: Nat, +turns: Chan(Unit)) -> IO(Nat):
  match tries:
    case 0n:
      IO.pure(Nat, 0n)
    case 1n+tries:
      IO.bind(Poll<&1, &1, Maybe<&1, Unit>, Unit>, Nat,
        Chan.try_recv(Unit, turns, 0),
        got => returned(got.one(got), turns, free(tries, turns)))

def turns(says: String, db: Db.Db) -> IO(Unit):
  Db.Db{_, _, _, _, _, _, _, _, slow} = db
  IO.bind(Nat, Unit, free(20n, slow), n =>
    IO.print(says ++ ": " ++ Nat.show(n)))

def at_once(+says: String, +db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    +now : Chan(U32) <- cell(0)
    +most : Chan(U32) <- cell(0)
    done : U32 <- forks(12n, db, now, most, Nil{})
    top : U32 <- peek(most)
    IO.print(says ++ ": " ++ U32.show(done) ++ " answered, at most " ++
      U32.show(top) ++ " at once")

# --- in what order ---

def noted(+log: Chan(U32), id: U32, conn: Db.Conn) -> IO(Db.Reply(U32)):
  do IO<Db.Reply(U32)>:
    had : U32 <- take(log)
    put(log, U32.add(U32.mul(had, 10), id))
    IO.sleep(10)
    counted(conn)

def asks(
  count: Nat,
  +id: U32,
  +db: Db.Db,
  +log: Chan(U32),
  had: List<&1, Chan(Db.Reply(U32))>
) -> IO(U32):
  match count:
    case 0n:
      collect(had, 0)
    case 1n+count:
      IO.bind(Chan(Db.Reply(U32)), U32, IO.fork(Db.Reply(U32),
        Db.read_slow(U32, db, conn => noted(log, id, conn))),
        chan => asks(count, U32.add(id, 1), db, log, chan <> had))

# --- what is left to the others ---

# a step that stays until it is let go
def held(let_go: Chan(Unit), conn: Db.Conn) -> IO(Db.Reply(U32)):
  IO.bind(Maybe<&1, Unit>, Db.Reply(U32), Chan.recv(Unit, let_go),
    _g => counted(conn))

def hold(+db: Db.Db, +let_go: Chan(Unit)) -> IO(Chan(Db.Reply(U32))):
  IO.fork(Db.Reply(U32),
    Db.read_slow(U32, db, conn => held(let_go, conn)))

def release(+let_go: Chan(Unit)) -> IO(Unit):
  IO.bind(Result<&1, &1, Unit, Unit>, Unit, Chan.send(Unit, let_go, Unit{}),
    _s => IO.pure(Unit, Unit{}))

def heard(says: String, got: Maybe<&1, Db.Reply(U32)>) -> IO(Unit):
  match got:
    case Some{got}:
      said(says, got)
    case None{}:
      IO.print("no answer")

def answer(says: String, chan: Chan(Db.Reply(U32))) -> IO(Unit):
  IO.bind(Maybe<&1, Db.Reply(U32)>, Unit, Chan.recv(Db.Reply(U32), chan),
    got => heard(says, got))

# whether the unmarked step was answered within 100 ms
def within_100(
  says: String,
  got: Poll<&1, &1, Maybe<&1, Db.Reply(U32)>, Unit>
) -> IO(Unit):
  match got:
    case Ready{_}:
      IO.print(says ++ ": answered")
    case Wait{_}:
      IO.print(says ++ ": waits")

# as many marked steps are held as may be, and one more asks: is there a reader
# for a step that isn't marked?
def beside(+says: String, +db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    +let_go : Chan(Unit) <- Chan.new(Unit, 3)
    +one : Chan(Db.Reply(U32)) <- hold(db, let_go)
    +two : Chan(Db.Reply(U32)) <- hold(db, let_go)
    +three : Chan(Db.Reply(U32)) <- hold(db, let_go)
    IO.sleep(30)
    +plain : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32),
      Db.read(U32, db, conn => counted(conn)))
    got : Poll<&1, &1, Maybe<&1, Db.Reply(U32)>, Unit> <-
      Chan.try_recv(Db.Reply(U32), plain, 100)
    within_100(says, got)
    release(let_go)
    release(let_go)
    release(let_go)
    answer("held", one)
    answer("held", two)
    answer("held", three)

# --- a step inside a step ---

def inner(+db: Db.Db, marked: Bool) -> IO(Db.Reply(U32)):
  match marked:
    case True{}:
      Db.read_slow(U32, db, conn => counted(conn))
    case False{}:
      Db.read(U32, db, conn => counted(conn))

def nested(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    told("marked in marked", Db.read_slow(U32, db, _c => inner(db, True{})))
    told("unmarked in marked", Db.read_slow(U32, db, _c => inner(db, False{})))
    told("write in marked", Db.read_slow(U32, db, _c =>
      Db.write(U32, db, conn => added(conn))))
    told("marked in unmarked", Db.read(U32, db, _c => inner(db, True{})))
    told("marked in write", Db.write(U32, db, _c => inner(db, True{})))

# takes that many turns away, and gives them back
def taken(count: Nat, +turns: Chan(Unit)) -> IO(Unit):
  match count:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+count:
      IO.bind(Maybe<&1, Unit>, Unit, Chan.recv(Unit, turns),
        _t => taken(count, turns))

def given(count: Nat, +turns: Chan(Unit)) -> IO(Unit):
  match count:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+count:
      IO.bind(Result<&1, &1, Unit, Unit>, Unit,
        Chan.send(Unit, turns, Unit{}), _s => given(count, turns))

# with no turn free, a marked step inside a step is told at once all the same
def nested_full(+db: Db.Db) -> IO(Unit):
  Db.Db{_, _, _, _, _, _, _, _, +slow} = db
  do IO<Unit>:
    +n : Nat <- free(20n, slow)
    taken(n, slow)
    told("marked in a step, no turn free",
      Db.write(U32, db, _c => inner(db, True{})))
    given(n, slow)

# with one turn only, so that one step ends before the next begins
def in_order(+db: Db.Db) -> IO(Unit):
  Db.Db{_, _, _, _, _, _, _, _, +slow} = db
  do IO<Unit>:
    n : Nat <- free(20n, slow)
    +rest : Nat = Nat.sub(n, 1n)
    taken(rest, slow)
    +log : Chan(U32) <- cell(0)
    _done : U32 <- asks(6n, 1, db, log, Nil{})
    saw : U32 <- peek(log)
    given(rest, slow)
    IO.print("marked steps began in the order " ++ U32.show(saw))

# --- every ending gives the turn back ---

def ending(+db: Db.Db, kind: U32, conn: Db.Conn) -> IO(Db.Reply(U32)):
  match kind:
    case 0:
      counted(conn)
    case 1:
      IO.pure(Db.Reply(U32), Db.refuse(U32, "no"))
    case 2:
      added(conn)
    case 3:
      failed(conn)
    case _:
      inner(db, True{})

def endings(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    told("answered", Db.read_slow(U32, db, conn => ending(db, 0, conn)))
    told("refused by the step", Db.read_slow(U32, db,
      conn => ending(db, 1, conn)))
    told("a change in it", Db.read_slow(U32, db,
      conn => ending(db, 2, conn)))
    told("a query that fails", Db.read_slow(U32, db,
      conn => ending(db, 3, conn)))
    told("a step in it", Db.read_slow(U32, db,
      conn => ending(db, 4, conn)))
    turns("turns free after them", db)

# thousands, a fifth of each ending, forked at once
def storm(
  count: Nat,
  +kind: U32,
  +db: Db.Db,
  had: List<&1, Chan(Db.Reply(U32))>
) -> IO(U32):
  match count:
    case 0n:
      collect(had, 0)
    case 1n+count:
      IO.bind(Chan(Db.Reply(U32)), U32, IO.fork(Db.Reply(U32),
        Db.read_slow(U32, db, conn => ending(db, U32.mod(kind, 5), conn))),
        chan => storm(count, U32.add(kind, 1), db, chan <> had))

def stormed(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    done : U32 <- storm(5000n, 0, db, Nil{})
    IO.print("of 5000 with failures mixed in, answered: " ++ U32.show(done))
    turns("turns free after them", db)
    at_once("and then", db)

# --- closing while marked steps wait ---

def marked_count(+db: Db.Db, +over: Chan(U32)) -> IO(Db.Reply(U32)):
  do IO<Db.Reply(U32)>:
    got : Db.Reply(U32) <- Db.read_slow(U32, db, +conn =>
      IO.bind(Unit, Db.Reply(U32), IO.sleep(30), _u => counted(conn)))
    _n : U32 <- up(over)
    return got

def closing(says: String, +db: Db.Db, +over: Chan(U32)) -> IO(U32):
  do IO<U32>:
    got : Db.Reply(Unit) <- Db.close(db)
    closed(says, got)
    peek(over)

def close_waits(+says: String, +db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    +over : Chan(U32) <- cell(0)
    +one : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), marked_count(db, over))
    +two : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), marked_count(db, over))
    +three : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32),
      marked_count(db, over))
    IO.sleep(10)
    n : U32 <- closing(says, db, over)
    IO.print(says ++ ": marked steps over when it returned: " ++ U32.show(n))
    answer("running or waiting", one)
    answer("running or waiting", two)
    answer("running or waiting", three)

# --- the databases ---

def queries() -> List<&2, Db.Query()>:
  [count(), add(), broken()]

def with(says: String, r: Db.Reply(Db.Db)) -> IO(Unit):
  match r:
    case Done{+db}:
      do IO<Unit>:
        IO.print("-- " ++ says)
        turns("turns", db)
        at_once("twelve asked", db)
        in_order(db)
        beside("an unmarked step beside them", db)
        nested(db)
        nested_full(db)
        endings(db)
        stormed(db)
        close_waits("close", db)
    case Fail{refusal}:
      IO.print("not open: " ++ Db.why(refusal))

def one(readers: U32, says: String, path: String) -> IO(Unit):
  IO.bind(Db.Reply(Db.Db), Unit,
    Db.open_with(readers, path, 1000, upgrades(), queries()),
    r => with(says, r))

def main() -> IO(Unit):
  do IO<Unit>:
    one(3, "three readers", "three.db")
    one(2, "two readers", "two.db")
    one(1, "one reader", "one.db")
    one(0, "no readers", "none.db")
    one(2, "not in WAL", ":memory:")
