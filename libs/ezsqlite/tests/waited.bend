# Reads beside one another on two to four readers, and a close behind them all:
# every one of them waits when it is asked, so every one runs. Each does some
# effects before it and inside it, so that in a thousand of these the event loop
# switches at every point of a read's way to its turn. Nothing here waits for a
# timer, so every run is the same. What is printed is in tests/waited.txt.
import Base
import ../main.bend as Db

def num() -> Db.Shape():
  Db.record([Db.field("n", Db.whole())])

def count() -> Db.Query():
  Db.select([], num(), "SELECT count(*) AS n FROM t")

def counted(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.reading(List<&2, Db.Of(num())>, U32, Db.all(count(), conn),
    _rows => Done{1})

# that many effects that wait for nothing
def idle(count: Nat) -> IO(Unit):
  match count:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+count:
      IO.bind(Nat, Unit, IO.now(), _n => idle(count))

def next(seed: U32) -> U32:
  U32.add(U32.mul(seed, 1103515245), 12345)

def pick(seed: U32, below: U32) -> U32:
  U32.mod(U32.div(seed, 65536), below)

def one(+db: Db.Db, before: Nat, inside: Nat) -> IO(Db.Reply(U32)):
  do IO<Db.Reply(U32)>:
    idle(before)
    Db.read(U32, db, conn =>
      IO.bind(Unit, Db.Reply(U32), idle(inside), _u => counted(conn)))

def spread(many: Nat, +seed: U32, +db: Db.Db) -> IO(List<&1, Chan(Db.Reply(U32))>):
  match many:
    case 0n:
      IO.pure(List<&1, Chan(Db.Reply(U32))>, Nil{})
    case 1n+many:
      +a : U32 = next(seed)
      +b : U32 = next(a)
      do IO<List<&1, Chan(Db.Reply(U32))>>:
        c : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32),
          one(db, U32.to_nat(pick(a, 62)), U32.to_nat(pick(b, 90))))
        rest : List<&1, Chan(Db.Reply(U32))> <- spread(many, next(b), db)
        return c <> rest

def bad(got: Maybe<&1, Db.Reply(U32)>) -> U32:
  match got:
    case Some{Done{_}}:
      0
    case _:
      1

def refused(all: List<&1, Chan(Db.Reply(U32))>) -> IO(U32):
  match all:
    case Nil{}:
      IO.pure(U32, 0)
    case Con{c, more}:
      do IO<U32>:
        got : Maybe<&1, Db.Reply(U32)> <- Chan.recv(Db.Reply(U32), c)
        rest : U32 <- refused(more)
        return U32.add(bad(got), rest)

def told(seed: U32, +n: U32, none: Bool) -> IO(Unit):
  match none:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.print("seed " ++ U32.show(seed) ++ ": " ++ U32.show(n) ++ " refused")

def closing(r: Db.Reply(Db.Db), +seed: U32) -> IO(U32):
  match r:
    case Done{+db}:
      +a : U32 = next(U32.add(seed, 77))
      +b : U32 = next(a)
      +readers : U32 = U32.add(2, pick(a, 3))
      do IO<U32>:
        all : List<&1, Chan(Db.Reply(U32))> <- spread(
          U32.to_nat(U32.add(readers, pick(b, 9))), next(b), db)
        over : Chan(Db.Reply(Unit)) <- IO.fork(Db.Reply(Unit), Db.close(db))
        +n : U32 <- refused(all)
        _c : Maybe<&1, Db.Reply(Unit)> <- Chan.recv(Db.Reply(Unit), over)
        told(seed, n, U32.is_eq(n, 0))
        return n
    case Fail{refusal}:
      IO.bind(Unit, U32, IO.print("not open: " ++ Db.why(refusal)),
        _u => IO.pure(U32, 1000000))

def scene(+seed: U32) -> IO(U32):
  +a : U32 = next(U32.add(seed, 77))
  do IO<U32>:
    r : Db.Reply(Db.Db) <- Db.open_with(U32.add(2, pick(a, 3)), "g.db", 5000,
      [["CREATE TABLE t (id INTEGER PRIMARY KEY)"]], [count()])
    closing(r, seed)

def scenes(many: Nat, +seed: U32, total: U32, hit: U32) -> IO(Unit):
  match many:
    case 0n:
      IO.print("refused " ++ U32.show(total) ++ " in " ++ U32.show(hit) ++
        " scenes")
    case 1n+many:
      do IO<Unit>:
        +n : U32 <- scene(seed)
        scenes(many, U32.add(seed, 1), U32.add(total, n),
          U32.add(hit, U32.min(n, 1)))

def main() -> IO(Unit):
  scenes(1000n, 0, 0, 0)
