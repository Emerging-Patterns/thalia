# Whether the computation that asks is in a step of a database already: it would
# wait for itself there, for ever. Trusted (held.c): the native runtime names
# the computation. On the JavaScript lane nothing does, so there no step is
# told so.
import Base

# `True{}` when it was in none, and now it is in this one
def enter(db: U32) -> IO(Bool):  # noqa: L001 trusted (held.c)
  import "./held.c"
  import "./held.js"

# it is out of it again
def leave(db: U32) -> IO(Unit):  # noqa: L001 trusted (held.c)
  import "./held.c"
  import "./held.js"

# whether the runtime names computations at all
def tells() -> IO(Bool):  # noqa: L001 trusted (held.c)
  import "./held.c"
  import "./held.js"

# what another computation is told while this one is in
def beside() -> IO(Bool):  # noqa: L001 asks the runtime (held.c)
  do IO<Bool>:
    got : Bool <- enter(0)
    leave(0)
    return got

# the answer of the computation that was forked
def answered(got: Maybe<&1, Bool>) -> Bool:  # noqa: L001 asks the runtime (held.c)
  match got:
    case Some{free}:
      free
    case None{}:
      False{}

# whether the runtime names computations as held.c needs: the same one after a
# wait, and another one apart. No database has the handle 0
def probed() -> IO(Bool):  # noqa: L001 asks the runtime (held.c)
  do IO<Bool>:
    first : Bool <- enter(0)
    IO.sleep(0)
    again : Bool <- enter(0)
    other : Chan(Bool) <- IO.fork(Bool, beside())
    free : Maybe<&1, Bool> <- Chan.recv(Bool, other)
    leave(0)
    return Bool.and(first, Bool.and(Bool.not(again), answered(free)))

# the same, where there is anything to ask about
def asked(tells: Bool) -> IO(Bool):  # noqa: L001 asks the runtime (held.c)
  match tells:
    case True{}:
      probed()
    case False{}:
      IO.pure(Bool, True{})

# False: a step inside a step would not be told
def named() -> IO(Bool):  # noqa: L001 asks the runtime (held.c)
  IO.bind(Bool, Bool, tells(), got => asked(got))
