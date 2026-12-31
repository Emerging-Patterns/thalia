# A step's turn on a connection, beside the gate that is shut while the WAL is
# emptied.
#
# The world it runs in is an argument, as in step.bend: `M` is what an action is
# (IO) and `C` names the turns, the gate and the mark. `take` has a turn (nothing
# once the database is closed) and `give` gives it back; `turned` asks `open`
# whether the gate is open and `await` to wait until it is. Those two are
# `look` and `through` below, which `stepped` gives it. They are made of `have`
# (takes the gate's value or the mark's: it waits for it when `waits`, and else
# says no when it isn't there) and `put` (puts it back). So the laws hold for
# this very code, in worlds that they can see (laws/defs/).
#
# The mark's value is there while an emptying goes on, and not otherwise. So
# the look of an ordinary step is one effect, which takes nothing: an event loop
# may run other steps between any two effects of one, and what a look had taken
# they would miss.
import Base

# the gate that who waits out an emptying goes through, and the emptying's mark:
# each one value, which is there or not
type Slot is Data:
  Gate{}
  Mark{}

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

# whether the gate is open, by whether the mark was there: one that was is put
# back, and an emptying goes on
def looked(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~C: Data,
  ~put: C -> Slot -> M(Unit),
  there: Bool,
  at: C
) -> M(Bool):
  match there:
    case True{}:
      bind(Unit, Bool, put(at, Mark{}), _p => pure(Bool, False{}))
    case False{}:
      pure(Bool, True{})

# the look, at the mark and not at the gate: those who go through the gate hand
# it on, and it isn't there while one has it from another. A look beside one
# that has the mark finds none and says open: that step keeps its turn though
# the WAL is being emptied
def look(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~C: Data,
  ~have: C -> Slot -> Bool -> M(Bool),
  ~put: C -> Slot -> M(Unit),
  +at: C
) -> M(Bool):
  bind(Bool, Bool, have(at, Mark{}, False{}), there =>
    looked(~M, ~pure, ~bind, ~C, ~put, there, at))

# goes through the gate, behind those who wait at it, each of whom lets in the
# next
def through(
  ~M: @-A: Type -> Type,
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~C: Data,
  ~have: C -> Slot -> Bool -> M(Bool),
  ~put: C -> Slot -> M(Unit),
  +at: C
) -> M(Unit):
  bind(Bool, Unit, have(at, Gate{}, True{}), _g => put(at, Gate{}))

# an emptying has the gate, and only then puts its mark
def shut(
  ~M: @-A: Type -> Type,
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~C: Data,
  ~have: C -> Slot -> Bool -> M(Bool),
  ~put: C -> Slot -> M(Unit),
  +at: C
) -> M(Unit):
  bind(Bool, Unit, have(at, Gate{}, True{}), _g => put(at, Mark{}))

# it takes the mark back, once a look that has it has put it back, before it
# gives the gate up
def reopen(
  ~M: @-A: Type -> Type,
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~C: Data,
  ~have: C -> Slot -> Bool -> M(Bool),
  ~put: C -> Slot -> M(Unit),
  +at: C
) -> M(Unit):
  bind(Bool, Unit, have(at, Mark{}, True{}), _m => put(at, Gate{}))

# `turned`, with the look above for its look and the way through the gate for
# its wait
def stepped(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~C: Data,
  ~take: C -> M(Maybe<&1, U32>),
  ~have: C -> Slot -> Bool -> M(Bool),
  ~put: C -> Slot -> M(Unit),
  ~give: C -> U32 -> M(Unit),
  rounds: Nat,
  at: C
) -> M(Maybe<&1, U32>):
  turned(~M, ~pure, ~bind, ~C, ~take,
    ~(at => look(~M, ~pure, ~bind, ~C, ~have, ~put, at)), ~give,
    ~(at => through(~M, ~bind, ~C, ~have, ~put, at)), rounds, at)
