# A transaction around a step, and the wait for whoever is writing.
#
# The world it runs in is an argument: `M` is what an action is (IO), `pure`
# and `bind` put actions together, `say` tells SQLite one thing and `wait` lets
# time pass. So the laws hold for this very code, in a world that they can see
# (laws/defs/World.bend).
import Base
import ./reply.bend as R

# what is said to SQLite around a step. `Begin{True{}}` takes the lock to write.
# It is refused as `Busy` when another connection has that
type Saying is Data:
  Begin{writes: Bool}
  Commit{}
  Rollback{}

# after COMMIT: the step's answer, or its work is undone
def committed(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~say: U32 -> Saying -> M(R.Reply(Unit)),
  -A: Data,
  conn: U32,
  value: A,
  heard: R.Reply(Unit)
) -> M(R.Reply(A)):
  match heard:
    case Done{_}:
      pure(R.Reply(A), Done{value})
    case Fail{refusal}:
      bind(R.Reply(Unit), R.Reply(A), say(conn, Rollback{}),
        _h => pure(R.Reply(A), Fail{refusal}))

# after a step: what it did is kept when it was to write and didn't refuse
def ended(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~say: U32 -> Saying -> M(R.Reply(Unit)),
  -A: Data,
  +conn: U32,
  writes: Bool,
  reply: R.Reply(A)
) -> M(R.Reply(A)):
  match writes reply:
    case True{} Done{value}:
      bind(R.Reply(Unit), R.Reply(A), say(conn, Commit{}),
        heard => committed(~M, ~pure, ~bind, ~say, A, conn, value, heard))
    case _ reply:
      bind(R.Reply(Unit), R.Reply(A), say(conn, Rollback{}),
        _h => pure(R.Reply(A), reply))

# after BEGIN: the step, another try while there are any, or no step
def begun(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~say: U32 -> Saying -> M(R.Reply(Unit)),
  -A: Data,
  +conn: U32,
  writes: Bool,
  step: M(R.Reply(A)),
  again: M(R.Reply(A)) -> M(R.Reply(A)),
  heard: R.Reply(Unit)
) -> M(R.Reply(A)):
  match heard:
    case Done{_}:
      bind(R.Reply(A), R.Reply(A), step,
        reply => ended(~M, ~pure, ~bind, ~say, A, conn, writes, reply))
    case Fail{R.Refusal{R.Busy{}, _}}:
      again(step)
    case Fail{refusal}:
      pure(R.Reply(A), Fail{refusal})

# a step within a transaction of its own. `tries` is how often it asks again
# when another connection is writing
def within(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~say: U32 -> Saying -> M(R.Reply(Unit)),
  ~wait: M(Unit),
  -A: Data,
  tries: Nat,
  +conn: U32,
  +writes: Bool,
  step: M(R.Reply(A))
) -> M(R.Reply(A)):
  match tries:
    case 0n:
      bind(R.Reply(Unit), R.Reply(A), say(conn, Begin{writes}),
        heard => begun(~M, ~pure, ~bind, ~say, A, conn, writes, step,
          _s => pure(R.Reply(A),
            Fail{R.Refusal{R.Busy{}, "the database is busy"}}), heard))
    case 1n+tries:
      bind(R.Reply(Unit), R.Reply(A), say(conn, Begin{writes}),
        heard => begun(~M, ~pure, ~bind, ~say, A, conn, writes, step,
          step => bind(Unit, R.Reply(A), wait,
            _u => within(~M, ~pure, ~bind, ~say, ~wait, A, tries, conn, writes,
              step)), heard))
