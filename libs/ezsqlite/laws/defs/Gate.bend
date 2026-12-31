# A gate that the laws can see: what a step's turn is had in instead of IO. It
# writes down what is done, and the gate is found as `looks` says.
import Base
import ../../src/turn.bend as Turn

# what a step does for its turn
type Deed is Data:
  Took{}
  Looked{open: Bool}
  Gave{conn: U32}
  Awaited{}

# how the gate is found, look after look (open when nothing is said), and what
# was done, the latest first
type World is Data:
  World{looks: List<&2, Bool>, done: List<&2, Deed>}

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

# one more deed
def note(world: World, deed: Deed) -> World:
  World{looks, done} = world
  World{looks, deed <> done}

# what the channel of turns has: a connection, or nothing once it is closed
type Turns is Data:
  Closed{}
  Has{conn: U32}

# a turn taken from it
def had(turns: Turns) -> Maybe<&1, U32>:
  match turns:
    case Closed{}:
      None{}
    case Has{conn}:
      Some{conn}

# the channel's answer
def take(turns: Turns) -> Act(Maybe<&1, U32>):
  world => (note(world, Took{}), had(turns))

# the next of `looks`, written down
def looked(looks: List<&2, Bool>, done: List<&2, Deed>) -> World & Bool:
  match looks:
    case Nil{}:
      (World{Nil{}, Looked{True{}} <> done}, True{})
    case Con{+open, more}:
      (World{more, Looked{open} <> done}, open)

# in the world as it is
def open.in(world: World) -> World & Bool:
  World{looks, done} = world
  looked(looks, done)

# a look at the gate
def open(_turns: Turns) -> Act(Bool):
  world => open.in(world)

# a turn given back
def give(_turns: Turns) -> U32 -> Act(Unit):
  conn => world => (note(world, Gave{conn}), Unit{})

# the wait for the gate to open
def await(_turns: Turns) -> Act(Unit):
  world => (note(world, Awaited{}), Unit{})

# src/turn.bend's own code, run here
def turned(
  rounds: Nat,
  turns: Turns,
  world: World
) -> World & Maybe<&1, U32>:
  Turn.turned(~Act, ~pure, ~bind, ~Turns, ~take, ~open, ~give, ~await, rounds,
    turns)(world)

# a gate that is found shut `shut` times and then open
def shut(times: Nat, then: List<&2, Bool>) -> List<&2, Bool>:
  match times:
    case 0n:
      True{} <> then
    case 1n+times:
      False{} <> shut(times, then)

# what standing aside that often leaves written
def asides(times: Nat, +conn: U32, done: List<&2, Deed>) -> List<&2, Deed>:
  match times:
    case 0n:
      done
    case 1n+times:
      asides(times, conn,
        Awaited{} <> Gave{conn} <> Looked{False{}} <> Took{} <> done)
