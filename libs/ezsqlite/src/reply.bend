# What is answered: a value, or why there is none. It is Base's `Result`, so
# `Done{value}` and `Fail{refusal}` say which.
import Base

# why there is no value: another connection has the lock, what was written
# breaks a constraint, which SQLite's extended number says, the step itself said no, there is no room, nothing may be
# written, the disk failed, the file is no sound database, it has been closed, or
# anything else. `Told` is the step's own no too (`stop`): the status a client is
# to get and where in what it sent the fault is
type Reason is Data:
  Busy{}
  Broken{code: U32}
  Own{}
  Full{}
  ReadOnly{}
  Io{}
  Corrupt{}
  Closed{}
  Other{}
  Told{status: U32, at: List<&2, String>}

# the reason, and what it says to people
type Refusal is Data:
  Refusal{reason: Reason, why: String}

# a value, or a refusal
def Reply(-A: Data) -> Data:
  Result<&2, &2, Refusal, A>

# whether another connection had the lock
def is_busy(refusal: Refusal) -> Bool:
  match refusal:
    case Refusal{Busy{}, _}:
      True{}
    case _:
      False{}

# whether a constraint would have been broken
def is_constraint(refusal: Refusal) -> Bool:
  match refusal:
    case Refusal{Broken{_}, _}:
      True{}
    case _:
      False{}

# whether it is a value that was to be the only one of its kind and isn't:
# UNIQUE (2067), PRIMARY KEY (1555) or a rowid (2579)
def is_unique(refusal: Refusal) -> Bool:
  match refusal:
    case Refusal{Broken{+code}, _}:
      Bool.or(U32.is_eq(code, 2067),
        Bool.or(U32.is_eq(code, 1555), U32.is_eq(code, 2579)))
    case _:
      False{}

# whether it is a foreign key (787)
def is_foreign(refusal: Refusal) -> Bool:
  match refusal:
    case Refusal{Broken{code}, _}:
      U32.is_eq(code, 787)
    case _:
      False{}

# whether a step said no by itself (`refuse`, `stop`)
def is_own(refusal: Refusal) -> Bool:
  match refusal:
    case Refusal{Own{}, _}:
      True{}
    case Refusal{Told{_, _}, _}:
      True{}
    case _:
      False{}

# whether the database or its disk had no room for what was written
def is_full(refusal: Refusal) -> Bool:
  match refusal:
    case Refusal{Full{}, _}:
      True{}
    case _:
      False{}

# whether the database can't be written to
def is_readonly(refusal: Refusal) -> Bool:
  match refusal:
    case Refusal{ReadOnly{}, _}:
      True{}
    case _:
      False{}

# whether reading or writing its files failed
def is_io(refusal: Refusal) -> Bool:
  match refusal:
    case Refusal{Io{}, _}:
      True{}
    case _:
      False{}

# whether the file is damaged, or no database. SQLite says so of some reads that
# the disk failed, too
def is_corrupt(refusal: Refusal) -> Bool:
  match refusal:
    case Refusal{Corrupt{}, _}:
      True{}
    case _:
      False{}

# whether the database has been closed
def is_closed(refusal: Refusal) -> Bool:
  match refusal:
    case Refusal{Closed{}, _}:
      True{}
    case _:
      False{}

# the status of a server that could not do as asked: 503 while the database is
# busy, has no room, can't be written or is closed, as by a server that stops:
# the same request may do later. 500 else
def status.of(+refusal: Refusal) -> U32:
  Bool.pick(U32, Bool.or(is_busy(refusal),
    Bool.or(is_full(refusal),
      Bool.or(is_readonly(refusal), is_closed(refusal)))), 503, 500)

# the status to answer a refusal with: a `stop`'s own, else by its reason
def status(refusal: Refusal) -> U32:
  match refusal:
    case Refusal{Told{status, _}, _}:
      status
    case Refusal{reason, why}:
      status.of(Refusal{reason, why})

# what it says to people
def why(refusal: Refusal) -> String:
  Refusal{_, why} = refusal
  why

# the refusal of a step by itself
def refuse(-A: Data, why: String) -> Reply(A):
  Fail{Refusal{Own{}, why}}

# a step that says no, with the status and the place a client is to be told
def stop(
  -A: Data,
  status: U32,
  at: List<&2, String>,
  msg: String
) -> IO(Reply(A)):
  IO.pure(Reply(A), Fail{Refusal{Told{status, at}, msg}})

# what a client is told of a refusal, made by `no`. A `stop` says its own status,
# place and message. Any other has its `why` logged and says none of it
def refused(
  -R: Data,
  refusal: Refusal,
  log: String -> IO(Unit),
  no: U32 -> List<&2, String> -> String -> R
) -> IO(R):
  match refusal:
    case Refusal{Told{status, at}, msg}:
      IO.pure(R, no(status, at, msg))
    case Refusal{reason, +why}:
      IO.bind(Unit, R, log(why), _u =>
        IO.pure(R, no(status(Refusal{reason, why}), [],
          "the database refused")))

def answer.on(
  -A: Data,
  -R: Data,
  got: Reply(A),
  log: String -> IO(Unit),
  ok: A -> R,
  no: U32 -> List<&2, String> -> String -> R
) -> IO(R):
  match got:
    case Done{value}:
      IO.pure(R, ok(value))
    case Fail{refusal}:
      refused(R, refusal, log, no)

# what a step answered, as whatever a client is answered: `ok` makes it of a
# value and `no` of a status, a place and a message
def answer(
  -A: Data,
  -R: Data,
  step: IO(Reply(A)),
  log: String -> IO(Unit),
  ok: A -> R,
  no: U32 -> List<&2, String> -> String -> R
) -> IO(R):
  IO.bind(Reply(A), R, step, got => answer.on(A, R, got, log, ok, no))

# a refusal as a `stop` of this status, place and message, when it is the one
# meant; any other as it is
def as_stop(
  meant: Bool,
  refusal: Refusal,
  status: U32,
  at: List<&2, String>,
  msg: String
) -> Refusal:
  match meant:
    case True{}:
      Refusal{Told{status, at}, msg}
    case False{}:
      refusal

# what was answered, one kind of refusal made a `stop`
def stopped_on(
  -A: Data,
  got: Reply(A),
  meant: Refusal -> Bool,
  status: U32,
  at: List<&2, String>,
  msg: String
) -> Reply(A):
  match got:
    case Done{value}:
      Done{value}
    case Fail{+refusal}:
      Fail{as_stop(meant(refusal), refusal, status, at, msg)}

# `step`, a UNIQUE, PRIMARY KEY or rowid that it breaks told as `stop` does
def on_unique(
  -A: Data,
  step: IO(Reply(A)),
  status: U32,
  at: List<&2, String>,
  msg: String
) -> IO(Reply(A)):
  IO.bind(Reply(A), Reply(A), step, got => IO.pure(Reply(A),
    stopped_on(A, got, refusal => is_unique(refusal), status, at, msg)))

# the same for a foreign key
def on_foreign(
  -A: Data,
  step: IO(Reply(A)),
  status: U32,
  at: List<&2, String>,
  msg: String
) -> IO(Reply(A)):
  IO.bind(Reply(A), Reply(A), step, got => IO.pure(Reply(A),
    stopped_on(A, got, refusal => is_foreign(refusal), status, at, msg)))

def then.on(
  -A: Data,
  -B: Data,
  got: Reply(A),
  go: A -> IO(Reply(B))
) -> IO(Reply(B)):
  match got:
    case Fail{refusal}:
      IO.pure(Reply(B), Fail{refusal})
    case Done{value}:
      go(value)

# what comes after a value, unless there is none
def then(
  -A: Data,
  -B: Data,
  act: IO(Reply(A)),
  go: A -> IO(Reply(B))
) -> IO(Reply(B)):
  IO.bind(Reply(A), Reply(B), act, got => then.on(A, B, got, go))

# an answer read on
def reading(
  -A: Data,
  -B: Data,
  act: IO(Reply(A)),
  read: A -> Reply(B)
) -> IO(Reply(B)):
  then(A, B, act, value => IO.pure(Reply(B), read(value)))
