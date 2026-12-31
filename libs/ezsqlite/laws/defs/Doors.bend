# A gate and an emptying's mark that the laws can see: src/turn.bend's way
# through them is run here instead of in IO. Each is one value that is there or
# not.
import Base
import ../../src/turn.bend as Turn

# the gate, of the two
def Gate() -> Turn.Slot:
  Turn.Gate{}

# and the mark
def Mark() -> Turn.Slot:
  Turn.Mark{}

# what is done: a turn taken or given back, one of the two looked for without
# waiting, waited for, or put back
type Deed is Data:
  Took{}
  Gave{conn: U32}
  Saw{slot: Turn.Slot, there: Bool}
  Got{slot: Turn.Slot}
  Put{slot: Turn.Slot}

# whether the gate's value and the mark's are there, whether others wait at the
# gate, and what was done, the latest first. The mark is not there when no
# emptying goes on, and while a look has it
type World is Data:
  World{gate: Bool, mark: Bool, others: Bool, done: List<&2, Deed>}

# what is done in it, instead of IO
def Act(-A: Type) -> Type:
  World -> World & A

# a value, with nothing done
def pure(-A: Type, value: A) -> Act(A):
  world => (world, value)

def bind.on(-A: Type, -B: Type, got: World & A, go: A -> Act(B)) -> World & B:
  (world, value) = got
  go(value)(world)

# one thing done and then the next
def bind(-A: Type, -B: Type, act: Act(A), go: A -> Act(B)) -> Act(B):
  world => bind.on(A, B, act(world), go)

# a turn taken: there is one to have
def take.in(world: World, conn: U32) -> World & Maybe<&1, U32>:
  World{gate, clear, others, done} = world
  (World{gate, clear, others, Took{} <> done}, Some{conn})

# src/turn.bend's `take`
def take(conn: U32) -> Act(Maybe<&1, U32>):
  world => take.in(world, conn)

# a turn given back
def give.in(world: World, conn: U32) -> World & Unit:
  World{gate, clear, others, done} = world
  (World{gate, clear, others, Gave{conn} <> done}, Unit{})

# src/turn.bend's `give`
def give(_at: U32) -> U32 -> Act(Unit):
  conn => world => give.in(world, conn)

# taken without waiting, if it is there
def seen.in(world: World, slot: Turn.Slot) -> World & Bool:
  World{+gate, +mark, others, done} = world
  match slot:
    case Turn.Gate{}:
      (World{False{}, mark, others, Saw{Gate(), gate} <> done}, gate)
    case Turn.Mark{}:
      (World{gate, False{}, others, Saw{Mark(), mark} <> done}, mark)

# waited for and taken. The gate is there again only once an emptying is over,
# and the mark that was taken back with it (the last two laws). A mark that a
# look has comes once it is put back
def got.in(world: World, slot: Turn.Slot) -> World & Bool:
  World{gate, mark, others, done} = world
  match slot:
    case Turn.Gate{}:
      (World{False{}, False{}, others, Got{Gate()} <> done}, True{})
    case Turn.Mark{}:
      (World{gate, False{}, others, Got{Mark()} <> done}, True{})

# one or the other, as asked
def have.in(world: World, slot: Turn.Slot, waits: Bool) -> World & Bool:
  match waits:
    case True{}:
      got.in(world, slot)
    case False{}:
      seen.in(world, slot)

# src/turn.bend's `have`
def have(_at: U32) -> Turn.Slot -> Bool -> Act(Bool):
  slot => waits => world => have.in(world, slot, waits)

# put back. A gate that others wait at is the next one's at once
def put.in(world: World, slot: Turn.Slot) -> World & Unit:
  World{gate, mark, others, done} = world
  match slot:
    case Turn.Gate{}:
      +others = others
      (World{Bool.not(others), mark, others, Put{Gate()} <> done}, Unit{})
    case Turn.Mark{}:
      (World{gate, True{}, others, Put{Mark()} <> done}, Unit{})

# src/turn.bend's `put`
def put(_at: U32) -> Turn.Slot -> Act(Unit):
  slot => world => put.in(world, slot)

# a put that hasn't happened yet: the event loop ran others just before it
def later(_at: U32) -> Turn.Slot -> Act(Unit):
  _slot => world => (world, Unit{})

# src/turn.bend's own code, run here
def look(world: World) -> World & Bool:
  Turn.look(~Act, ~pure, ~bind, ~U32, ~have, ~put, 0)(world)

# and the other ways through them
def through(world: World) -> World & Unit:
  Turn.through(~Act, ~bind, ~U32, ~have, ~put, 0)(world)

# an emptying's start
def shut(world: World) -> World & Unit:
  Turn.shut(~Act, ~bind, ~U32, ~have, ~put, 0)(world)

# and its end
def reopen(world: World) -> World & Unit:
  Turn.reopen(~Act, ~bind, ~U32, ~have, ~put, 0)(world)

# a step's turn, had as main.bend has it
def stepped(
  rounds: Nat,
  conn: U32,
  world: World
) -> World & Maybe<&1, U32>:
  Turn.stepped(~Act, ~pure, ~bind, ~U32, ~take, ~have, ~put, ~give,
    rounds, conn)(world)

# a look that the event loop stopped before it put back what it took
def halfway.in(got: World & Bool) -> World:
  (world, _open) = got
  world

# the same, of a world
def halfway(world: World) -> World:
  halfway.in(Turn.look(~Act, ~pure, ~bind, ~U32, ~have, ~later, 0)(world))
