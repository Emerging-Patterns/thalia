# An emptying of the WAL waits behind the steps already running and not behind
# those that wait for a turn. (But for one that looks in the very moment that
# another does: laws/OnlyAnEmptyingShutsTheGate.bend.)
# While it goes on the gate is shut, and a reading step that waited for a reader
# then gets one, finds the gate shut and gives the reader back before it waits
# for the gate: it runs nothing with it. It keeps a turn only straight after a
# look that found the gate open. A writing step looks at no gate, and a step
# whose database is closed gets no turn and looks at none either.
#
# Internal. Trusted, not proved: that main.bend's `trim` shuts the gate
# (src/turn.bend's `shut`) before it asks for the first reader, that a channel
# serves who waits in the order they came, and tests/wal.bend runs it. A step
# stands aside for as many emptyings as it is given rounds, which is a million,
# and then keeps its turn without looking.
import Base
import ./defs/Gate.bend as G
import ../src/pool.bend as Pool

# LAW: a reading step behind a shut gate gives its turn back each time, and
# keeps it once the gate is open
law a_step_behind_a_shut_gate_holds_no_reader:
  for +times: Nat
  for +more: Nat
  for +conn: U32
  for +then: List<&2, Bool>
  for +done: List<&2, G.Deed>
  {G.turned(1n+Nat.add(times, more), G.Has{conn},
      G.World{G.shut(times, then), done})
    == (G.World{then, G.Looked{True{}} <> G.Took{} <>
        G.asides(times, conn, done)}, Some{conn})
    : G.World & Maybe<&1, U32>}

# LAW: a writing step takes its turn and looks at nothing
law a_writing_step_looks_at_no_gate:
  for +conn: U32
  for +looks: List<&2, Bool>
  for +done: List<&2, G.Deed>
  {G.turned(Pool.rounds(False{}), G.Has{conn}, G.World{looks, done})
    == (G.World{looks, G.Took{} <> done}, Some{conn})
    : G.World & Maybe<&1, U32>}

# LAW: nor does a step that gets no turn
law no_turn_no_look:
  for +rounds: Nat
  for +looks: List<&2, Bool>
  for +done: List<&2, G.Deed>
  {G.turned(rounds, G.Closed{}, G.World{looks, done})
    == (G.World{looks, G.Took{} <> done}, None{})
    : G.World & Maybe<&1, U32>}
