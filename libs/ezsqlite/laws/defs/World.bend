# A database that the laws can see: what a transaction runs in instead of IO.
# It says of BEGIN, COMMIT and ROLLBACK what SQLite's documents say of them.
import Base
import ../../src/reply.bend as R
import ../../src/step.bend as Step

# what happens when BEGIN or COMMIT is said: it is done, another program has
# the lock and leaves this content behind, or there is an error
type Turn is Data:
  Goes{}
  Others{now: String}
  Breaks{why: R.Refusal}

# a database's content, which is any text; what an open transaction has made
# of it; and what is going to happen, all of it done when nothing is said
type World is Data:
  World{kept: String, open: Maybe<&2, String>, events: List<&2, Turn>}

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

# BEGIN takes a copy of what is kept, unless there is one
def begin(
  +kept: String,
  open: Maybe<&2, String>,
  events: List<&2, Turn>
) -> World & R.Reply(Unit):
  match open events:
    case Some{open} events:
      (World{kept, Some{open}, events},
        Fail{R.Refusal{R.Other{}, "a transaction is open"}})
    case None{} Con{Others{now}, events}:
      (World{now, None{}, events}, Fail{R.Refusal{R.Busy{}, "locked"}})
    case None{} Con{Breaks{why}, events}:
      (World{kept, None{}, events}, Fail{why})
    case None{} Con{Goes{}, events}:
      (World{kept, Some{kept}, events}, Done{Unit{}})
    case None{} Nil{}:
      (World{kept, Some{kept}, Nil{}}, Done{Unit{}})

# COMMIT keeps it, unless it fails: then it is still open
def commit(
  kept: String,
  open: Maybe<&2, String>,
  events: List<&2, Turn>
) -> World & R.Reply(Unit):
  match open events:
    case None{} events:
      (World{kept, None{}, events},
        Fail{R.Refusal{R.Other{}, "no transaction is open"}})
    case Some{open} Con{Others{_}, events}:
      (World{kept, Some{open}, events}, Fail{R.Refusal{R.Busy{}, "locked"}})
    case Some{open} Con{Breaks{why}, events}:
      (World{kept, Some{open}, events}, Fail{why})
    case Some{open} Con{Goes{}, events}:
      (World{open, None{}, events}, Done{Unit{}})
    case Some{open} Nil{}:
      (World{open, None{}, Nil{}}, Done{Unit{}})

def begin.of(world: World) -> World & R.Reply(Unit):
  World{kept, open, events} = world
  begin(kept, open, events)

def commit.of(world: World) -> World & R.Reply(Unit):
  World{kept, open, events} = world
  commit(kept, open, events)

# ROLLBACK forgets it
def rollback(world: World) -> World & R.Reply(Unit):
  World{kept, _, events} = world
  (World{kept, None{}, events}, Done{Unit{}})

# what SQLite does with a saying
def say(_conn: U32, saying: Step.Saying) -> Act(R.Reply(Unit)):
  match saying:
    case Step.Begin{_}:
      world => begin.of(world)
    case Step.Commit{}:
      world => commit.of(world)
    case Step.Rollback{}:
      world => rollback(world)

# time goes by; what others do meanwhile is in the events
def wait() -> Act(Unit):
  world => (world, Unit{})

# what a step makes of a database's content, and its answer
def Does(-A: Data) -> Type:
  String -> String & R.Reply(A)

# the world after a step on the open transaction
def opened(
  -A: Data,
  kept: String,
  events: List<&2, Turn>,
  got: String & R.Reply(A)
) -> World & R.Reply(A):
  (open, reply) = got
  (World{kept, Some{open}, events}, reply)

# the world after a step with none open
def outside(
  -A: Data,
  events: List<&2, Turn>,
  got: String & R.Reply(A)
) -> World & R.Reply(A):
  (kept, reply) = got
  (World{kept, None{}, events}, reply)

# a step works on the open transaction. With none open SQLite keeps each change
# at once, and so does this
def does(-A: Data, step: Does(A), world: World) -> World & R.Reply(A):
  match world:
    case World{kept, Some{open}, events}:
      opened(A, kept, events, step(open))
    case World{kept, None{}, events}:
      outside(A, events, step(kept))

# a step within its transaction (src/step.bend), in this world
def run(
  -A: Data,
  tries: Nat,
  writes: Bool,
  step: Does(A),
  world: World
) -> World & R.Reply(A):
  Step.within(~Act, ~pure, ~bind, ~say, ~wait(), A, tries, 0, writes,
    world => does(A, step, world))(world)
