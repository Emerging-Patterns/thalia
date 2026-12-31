# A step's turn on a connection, beside the gate that is shut while the WAL is
# emptied.
#
# The world it runs in is an argument, as in step.bend: `M` is what an action is
# (IO) and `C` names the turns and the gate. `take` has a turn (nothing once the
# database is closed), `open` looks at the gate, `give` gives a turn back and
# `await` waits for the gate to open. So the laws hold for this very code, in a
# world that they can see (laws/defs/Gate.bend).
import Base

# a reading step keeps its turn when the gate is open. Behind a shut one it
# gives it back before it waits, so that the emptying has it, and asks again
# once the gate is open
def aside(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~C: Data,
  ~give: C -> U32 -> M(Unit),
  ~await: C -> M(Unit),
  clear: Bool,
  conn: U32,
  +at: C,
  again: M(Maybe<&1, U32>)
) -> M(Maybe<&1, U32>):
  match clear:
    case True{}:
      pure(Maybe<&1, U32>, Some{conn})
    case False{}:
      bind(Unit, Maybe<&1, U32>, give(at, conn),
        _g => bind(Unit, Maybe<&1, U32>, await(at), _w => again))

# a reading step looks at the gate once it has its turn, not before: who waits
# for a turn would else be ahead of the emptying, one step each
def taken(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~C: Data,
  ~open: C -> M(Bool),
  ~give: C -> U32 -> M(Unit),
  ~await: C -> M(Unit),
  got: Maybe<&1, U32>,
  +at: C,
  again: M(Maybe<&1, U32>)
) -> M(Maybe<&1, U32>):
  match got:
    case Some{conn}:
      bind(Bool, Maybe<&1, U32>, open(at), clear =>
        aside(~M, ~pure, ~bind, ~C, ~give, ~await, clear, conn, at, again))
    case None{}:
      pure(Maybe<&1, U32>, None{})

# a step's turn: `rounds` is how many emptyings it stands aside for, none for a
# writing step (pool.bend's `rounds`)
def turned(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~C: Data,
  ~take: C -> M(Maybe<&1, U32>),
  ~open: C -> M(Bool),
  ~give: C -> U32 -> M(Unit),
  ~await: C -> M(Unit),
  rounds: Nat,
  +at: C
) -> M(Maybe<&1, U32>):
  match rounds:
    case 0n:
      take(at)
    case 1n+rounds:
      bind(Maybe<&1, U32>, Maybe<&1, U32>, take(at), got =>
        taken(~M, ~pure, ~bind, ~C, ~open, ~give, ~await, got, at,
          turned(~M, ~pure, ~bind, ~C, ~take, ~open, ~give, ~await, rounds,
            at)))
