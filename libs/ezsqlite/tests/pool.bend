# A database's writer and its readers: what a step that reads is told of a
# change, that a step inside a step is refused and waits for nothing, that
# reading goes on beside a write, and what each sees. What is printed is in
# tests/pool.txt.
import Base
import ../main.bend as Db

def upgrades() -> List<&2, List<&2, String>>:
  [["CREATE TABLE t (n INT NOT NULL)"]]

def num() -> Db.Shape():
  Db.record([Db.field("n", Db.whole())])

def count() -> Db.Query():
  Db.select([], num(), "SELECT count(*) AS n FROM t")

# a count that takes a second or so
def long() -> Db.Query():
  Db.select([], num(), "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL " ++
    "SELECT x + 1 FROM c WHERE x < 3000000) SELECT count(*) AS n FROM c")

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

def worked(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.reading(List<&2, Db.Of(num())>, U32, Db.all(long(), conn),
    rows => Done{first(rows)})

def added(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.run(add(), conn)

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

def read(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.read(U32, db, conn => counted(conn))

def slow(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.read(U32, db, conn => worked(conn))

def write(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.write(U32, db, conn => added(conn))

# a step, then another inside it
def twice(+db: Db.Db, outer: Bool, inner: IO(Db.Reply(U32))) -> IO(Db.Reply(U32)):
  match outer:
    case True{}:
      Db.write(U32, db, _c => inner)
    case False{}:
      Db.read(U32, db, _c => inner)

# closing from inside a step would wait for that step
def within(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.read(U32, db, _c => IO.bind(Db.Reply(Unit), Db.Reply(U32), Db.close(db),
    got => IO.bind(Unit, Db.Reply(U32), closed("close in a step", got),
      _u => IO.pure(Db.Reply(U32), Done{0}))))

def heard(says: String, got: Maybe<&1, Db.Reply(U32)>) -> IO(Unit):
  match got:
    case Some{got}:
      said(says, got)
    case None{}:
      IO.print("no answer")

def answer(says: String, chan: Chan(Db.Reply(U32))) -> IO(Unit):
  IO.bind(Maybe<&1, Db.Reply(U32)>, Unit, Chan.recv(Db.Reply(U32), chan),
    got => heard(says, got))

# what a step sees before and after it waits
def moment(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.read(U32, db, +conn => Db.then(U32, U32, counted(conn), +one =>
    IO.bind(Unit, Db.Reply(U32), IO.sleep(200), _u =>
      Db.reading(U32, U32, counted(conn),
        two => Done{U32.sub(two, one)}))))

def steps(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    told("write", write(db))
    told("read after it", read(db))
    told("a change in a reading step", Db.read(U32, db, conn => added(conn)))
    told("nothing came of it", read(db))
    told("read in read", twice(db, False{}, read(db)))
    told("write in read", twice(db, False{}, write(db)))
    told("read in write", twice(db, True{}, read(db)))
    told("write in write", twice(db, True{}, write(db)))
    told("close in a step, then", within(db))
    told("still open", read(db))

# whether the step that waits is still in its wait: the write didn't wait for it
def going(got: Poll<&1, &1, Maybe<&1, Db.Reply(U32)>, Unit>) -> IO(Unit):
  match got:
    case Ready{_}:
      IO.print("the reading step had ended")
    case Wait{_}:
      IO.print("the reading step goes on")

# several slow reads, and a write and a read beside them
def beside(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    +one : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), slow(db))
    +two : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), slow(db))
    +seen : Chan(Db.Reply(U32)) <- IO.fork(Db.Reply(U32), moment(db))
    IO.sleep(50)
    told("write beside them", write(db))
    told("read beside them", read(db))
    still : Poll<&1, &1, Maybe<&1, Db.Reply(U32)>, Unit> <-
      Chan.try_recv(Db.Reply(U32), seen, 0)
    going(still)
    answer("changed in the step that saw one moment", seen)
    answer("slow", one)
    answer("slow", two)

def with(r: Db.Reply(Db.Db)) -> IO(Unit):
  match r:
    case Done{+db}:
      do IO<Unit>:
        steps(db)
        beside(db)
        shut("close", db)
    case Fail{refusal}:
      IO.print("not open: " ++ Db.why(refusal))

def memory(r: Db.Reply(Db.Db)) -> IO(Unit):
  match r:
    case Done{+db}:
      do IO<Unit>:
        told("memory: write", write(db))
        told("memory: read after it", read(db))
        told("memory: a change in a reading step",
          Db.read(U32, db, conn => added(conn)))
        shut("memory: close", db)
    case Fail{refusal}:
      IO.print("not open: " ++ Db.why(refusal))

# four readers, not the two of `open`: two slow reads, one that waits and one
# more are read beside each other here
def opened(path: String) -> IO(Db.Reply(Db.Db)):
  Db.open_with(4, path, 1000, upgrades(), [count(), long(), add()])

def main() -> IO(Unit):
  do IO<Unit>:
    a : Db.Reply(Db.Db) <- opened("pool.db")
    with(a)
    b : Db.Reply(Db.Db) <- opened(":memory:")
    memory(b)
