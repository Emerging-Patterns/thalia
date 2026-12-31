# What is asked after `close`, while it waits, and of it twice: every one comes
# back. What is printed is in tests/closed.txt.
import Base
import ../main.bend as Db
import ./reasons.bend as Reasons

def upgrades() -> List<&2, List<&2, String>>:
  [["CREATE TABLE t (n INT NOT NULL)", "INSERT INTO t VALUES (1)"]]

def num() -> Db.Shape():
  Db.record([Db.field("n", Db.whole())])

def count() -> Db.Query():
  Db.select([], num(), "SELECT count(*) AS n FROM t")

def add() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT INTO t VALUES (1)")

def first(rows: List<&2, Db.Of(num())>) -> U32:
  match rows:
    case Nil{}:
      0
    case Con{row, _}:
      Db.at(num(), "n", row)

def counted(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.reading(List<&2, Db.Of(num())>, U32, Db.all(count(), conn),
    rows => Done{first(rows)})

# a step that stays a moment on its connection
def slowly(conn: Db.Conn) -> IO(Db.Reply(U32)):
  IO.bind(Unit, Db.Reply(U32), IO.sleep(30), _u => counted(conn))

def added(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.run(add(), conn)

def said(says: String, got: Db.Reply(U32)) -> IO(Unit):
  match got:
    case Done{_}:
      IO.print(says ++ ": done")
    case Fail{+refusal}:
      IO.print(says ++ ": refused " ++ Reasons.reason(refusal) ++ ", "
        ++ Db.why(refusal))

def told(says: String, step: IO(Db.Reply(U32))) -> IO(Unit):
  IO.bind(Db.Reply(U32), Unit, step, got => said(says, got))

def closed(says: String, got: Db.Reply(Unit)) -> IO(Unit):
  match got:
    case Done{_}:
      IO.print(says ++ ": done")
    case Fail{+refusal}:
      IO.print(says ++ ": refused " ++ Reasons.reason(refusal) ++ ", "
        ++ Db.why(refusal))

def shut(says: String, db: Db.Db) -> IO(Unit):
  IO.bind(Db.Reply(Unit), Unit, Db.close(db), got => closed(says, got))

# what a close that was forked answered
def ended(says: String, got: Maybe<&1, Db.Reply(Unit)>) -> IO(Unit):
  match got:
    case Some{got}:
      closed(says, got)
    case None{}:
      IO.print("no answer")

def over(says: String, chan: Chan(Db.Reply(Unit))) -> IO(Unit):
  IO.bind(Maybe<&1, Db.Reply(Unit)>, Unit, Chan.recv(Db.Reply(Unit), chan),
    got => ended(says, got))

def heard(says: String, got: Maybe<&1, Db.Reply(U32)>) -> IO(Unit):
  match got:
    case Some{got}:
      said(says, got)
    case None{}:
      IO.print("no answer")

def answer(says: String, chan: Chan(Db.Reply(U32))) -> IO(Unit):
  IO.bind(Maybe<&1, Db.Reply(U32)>, Unit, Chan.recv(Db.Reply(U32), chan),
    got => heard(says, got))

# whatever it was answered: that it came back
def back(says: String, chan: Chan(Db.Reply(U32))) -> IO(Unit):
  IO.bind(Maybe<&1, Db.Reply(U32)>, Unit, Chan.recv(Db.Reply(U32), chan),
    _got => IO.print(says ++ ": came back"))

def read(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.read(U32, db, conn => slowly(conn))

def write(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.write(U32, db, conn => added(conn))

def marked(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.read_slow(U32, db, conn => slowly(conn))

# more of every kind than there are connections, then close, then more
def waiting(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    +r1 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), read(db))
    +r2 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), read(db))
    +r3 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), read(db))
    +r4 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), read(db))
    +w1 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), write(db))
    +w2 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), write(db))
    +m1 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), marked(db))
    +m2 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), marked(db))
    +m3 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), marked(db))
    IO.sleep(5)
    +first : Chan(Db.Reply(Unit)) <- IO.fork(Db.Reply(Unit), Db.close(db))
    IO.sleep(5)
    +later : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), read(db))
    +latew : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), write(db))
    +latem : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), marked(db))
    answer("read before close", r1)
    answer("read before close", r2)
    answer("read before close", r3)
    answer("read before close", r4)
    answer("write before close", w1)
    answer("write before close", w2)
    answer("marked before close", m1)
    answer("marked before close", m2)
    answer("marked before close", m3)
    over("close", first)
    back("read while it closed", later)
    back("write while it closed", latew)
    back("marked while it closed", latem)
    told("read after", read(db))
    told("write after", write(db))
    told("marked after", marked(db))
    shut("close again", db)
    told("read after that", read(db))

# two closes at once while marked steps run, and others wait
def twice(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    +m1 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), marked(db))
    +m2 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), marked(db))
    +m3 : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), marked(db))
    IO.sleep(5)
    +one : Chan(Db.Reply(Unit)) <- IO.fork(Db.Reply(Unit), Db.close(db))
    +two : Chan(Db.Reply(Unit)) <- IO.fork(Db.Reply(Unit), Db.close(db))
    over("first of two closes", one)
    over("second of two closes", two)
    answer("marked beside them", m1)
    answer("marked beside them", m2)
    answer("marked beside them", m3)

def with(r: Db.Reply(Db.Db), second: Bool) -> IO(Unit):
  match r second:
    case Done{db} False{}:
      waiting(db)
    case Done{db} True{}:
      twice(db)
    case Fail{refusal} _:
      IO.print("not open: " ++ Db.why(refusal))

def run(second: Bool, readers: U32, path: String) -> IO(Unit):
  IO.bind(Db.Reply(Db.Db), Unit,
    Db.open_with(readers, path, 1000, upgrades(), [count(), add()]),
    r => with(r, second))

def both(says: String, +readers: U32, +path: String) -> IO(Unit):
  do IO<Unit>:
    IO.print("-- " ++ says)
    run(False{}, readers, path)
    run(True{}, readers, path)

def main() -> IO(Unit):
  do IO<Unit>:
    both("four readers", 4, "four.db")
    both("two readers", 2, "two.db")
    both("one reader", 1, "one.db")
    both("no readers", 0, "none.db")
    both("not in WAL", 2, ":memory:")
