# One program of several on the same file; tests/together.py runs them. They
# speak on stderr: what goes to stdout is held back, and lost with a kill -9.
#   count N     reads the counter and writes it back one higher, N times
#   pairs N     writes a pair of rows in each step, and says each that is kept
#   gap MS      writes one of a pair, says so, and the other so much later
#   hold MS     keeps the lock for so long
#   once MS     counts one up, waiting MS at most
#   read MS     reads the counter twice in one step, MS apart
import Base
import ../main.bend as Db
import ./reasons.bend as Reasons

def upgrades() -> List<&2, List<&2, String>>:
  [["CREATE TABLE counter (n INT NOT NULL)", "INSERT INTO counter VALUES (0)"],
    ["CREATE TABLE pairs (step INT NOT NULL, half TEXT NOT NULL)"]]

def n() -> Db.Shape():
  Db.record([Db.field("n", Db.whole())])

def now() -> Db.Query():
  Db.select(Nil{}, n(), "SELECT n FROM counter")

def set() -> Db.Query():
  Db.change([Db.field("n", Db.whole())], Db.nothing(), "UPDATE counter SET n = :n")

def kept() -> Db.Shape():
  Db.record([Db.field("step", Db.whole())])

def half() -> Db.Query():
  Db.change([Db.field("half", Db.text())], kept(),
    "INSERT INTO pairs SELECT (SELECT count(*) FROM pairs) / 2, :half")

def number(rows: List<&2, Db.Of(n())>) -> U32:
  match rows:
    case Nil{}:
      0
    case Con{row, _}:
      Db.at(n(), "n", row)

def step_of(rows: List<&2, Db.Of(kept())>) -> U32:
  match rows:
    case Nil{}:
      0
    case Con{row, _}:
      Db.at(kept(), "step", row)

def read_n(conn: Db.Conn) -> IO(Db.Reply(U32)):
  Db.reading(List<&2, Db.Of(n())>, U32, Db.all(now(), conn),
    rows => Done{number(rows)})

def up(+db: Db.Db, +slow: U32) -> IO(Db.Reply(U32)):
  Db.write(U32, db, +conn => Db.then(U32, U32, read_n(conn), +was =>
    IO.bind(Unit, Db.Reply(U32), IO.sleep(slow),
      _u => Db.run(set(), conn)("n", U32.add(was, 1)))))

def pair(+db: Db.Db) -> IO(Db.Reply(U32)):
  Db.write(U32, db, +conn =>
    Db.then(List<&2, Db.Of(kept())>, U32, Db.all(half(), conn)("half", "one"),
      _r => Db.reading(List<&2, Db.Of(kept())>, U32,
        Db.all(half(), conn)("half", "two"), rows => Done{step_of(rows)})))

def gap(+db: Db.Db, +ms: U32) -> IO(Db.Reply(U32)):
  Db.write(U32, db, +conn =>
    Db.then(List<&2, Db.Of(kept())>, U32, Db.all(half(), conn)("half", "one"),
      _r => IO.bind(Unit, Db.Reply(U32), IO.print_err("wrote one"),
        _u => IO.bind(Unit, Db.Reply(U32), IO.sleep(ms),
          _v => Db.reading(List<&2, Db.Of(kept())>, U32,
            Db.all(half(), conn)("half", "two"), rows => Done{step_of(rows)})))))

def twice(+db: Db.Db, +ms: U32) -> IO(Db.Reply(U32)):
  Db.read(U32, db, +conn => Db.then(U32, U32, read_n(conn), +one =>
    IO.bind(Unit, Db.Reply(U32), IO.sleep(ms), _u =>
      Db.reading(U32, U32, read_n(conn), two => Done{U32.sub(two, one)}))))

def show(says: String, r: Db.Reply(U32)) -> String:
  match r:
    case Done{n}:
      says ++ " " ++ U32.show(n)
    case Fail{+refusal}:
      says ++ " refused " ++ Reasons.reason(refusal) ++ " " ++ Db.why(refusal)

def many(
  ~act: Db.Db -> U32 -> IO(Db.Reply(U32)),
  times: Nat,
  +db: Db.Db,
  +ms: U32,
  +says: String
) -> IO(Unit):
  match times:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+times:
      IO.bind(Db.Reply(U32), Unit, act(db, ms), r =>
        IO.bind(Unit, Unit, IO.print_err(show(says, r)),
          _u => many(~act, times, db, ms, says)))

def does(what: String, +n: U32, +db: Db.Db) -> IO(Unit):
  match what:
    case "count":
      many(~(db => ms => up(db, ms)), U32.to_nat(n), db, 0, "n")
    case "pairs":
      many(~(db => _ms => pair(db)), U32.to_nat(n), db, 0, "kept")
    case "gap":
      many(~(db => ms => gap(db, ms)), 1n, db, n, "kept")
    case "hold":
      many(~(db => ms => up(db, ms)), 1n, db, n, "held")
    case "once":
      many(~(db => ms => up(db, ms)), 1n, db, 0, "n")
    case "read":
      many(~(db => ms => twice(db, ms)), 1n, db, n, "changed by")
    case _:
      IO.print_err("what?")

def opened(what: String, +n: U32, r: Db.Reply(Db.Db)) -> IO(Unit):
  match r:
    case Done{+db}:
      IO.bind(Unit, Unit, IO.print_err("open"), _u => does(what, n, db))
    case Fail{+refusal}:
      IO.print_err("not open: " ++ Reasons.reason(refusal) ++ " " ++ Db.why(refusal))

def patience(+what: String, n: U32) -> U32:
  Bool.pick(U32, String.eq(what, "once"), n, 20000)

def told(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{+what, Con{n, _}}}:
      +n = Maybe.default(&2, U32, U32.read(n), 0)
      IO.bind(Db.Reply(Db.Db), Unit, Db.open("together.db", patience(what, n),
        upgrades(), [now(), set(), half()]), r => opened(what, n, r))
    case _:
      IO.print_err("what?")

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => told(args))
