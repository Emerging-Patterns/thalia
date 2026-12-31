# Only an emptying of the WAL sends a reading step aside, and one that waited for
# it keeps the turn it asks for next. So a step that was waiting when `close`
# was asked for is never sent back to wait behind `close`, whatever the timers
# do and wherever the event loop switches.
#
# The mark is there while an emptying goes on and not otherwise, and a look
# takes nothing when there is none. An emptying has the gate, then puts the
# mark; at its end it takes the mark back, then gives the gate up. Those who go
# through the gate hand its one value on, one to the next, and no look is at
# that value.
#
# A look that finds the mark takes it and puts it back, and the event loop may
# run other steps between. A look beside it then finds none and keeps its turn
# though the WAL is being emptied. That costs the emptying one more step to wait
# for, which it bounds by its time already, and refuses nobody.
#
# Internal. Trusted, not proved: that main.bend gives the gate and the mark a
# channel each, the gate with its value and the mark without when a database
# opens; that a channel serves who waits in the order they came; that Bend's
# event loop runs computations in the order that they were woken or put aside,
# each until it waits, for 64 effects at most; and that `close` goes through the
# gate before it asks for the readers' turns. tests/emptying.bend and
# tests/closed.bend run it.
#
# also rests on: laws/AnEmptyingWaitsOnlyForRunningSteps.bend
import Base
import ./defs/Doors.bend as D

# LAW: a look with no emptying takes nothing, changes nothing and finds none,
# whoever has the gate
law a_look_with_no_emptying_takes_nothing:
  for gate: Bool
  for others: Bool
  for done: List<&2, D.Deed>
  {D.look(D.World{gate, False{}, others, done})
    == (D.World{gate, False{}, others, D.Saw{D.Mark(), False{}} <> done},
      True{})
    : D.World & Bool}

# LAW: no step is sent aside beside a look that hasn't put back what it took,
# whether it took the mark of an emptying or there was none to take
law a_step_beside_a_look_keeps_its_turn:
  for more: Nat
  for +conn: U32
  for gate: Bool
  for +mark: Bool
  for others: Bool
  for done: List<&2, D.Deed>
  {D.stepped(1n+more, conn, D.halfway(D.World{gate, mark, others, done}))
    == (D.World{gate, False{}, others,
        D.Saw{D.Mark(), False{}} <> D.Took{} <> D.Saw{D.Mark(), mark} <>
        done}, Some{conn})
    : D.World & Maybe<&1, U32>}

# LAW: a step that finds an emptying waits for it once, and then keeps the turn
# it asks for, also when the gate is already the next one's
law a_step_that_waited_keeps_its_turn:
  for more: Nat
  for +conn: U32
  for gate: Bool
  for +others: Bool
  for done: List<&2, D.Deed>
  {D.stepped(2n+more, conn, D.World{gate, True{}, others, done})
    == (D.World{Bool.not(others), False{}, others,
        D.Saw{D.Mark(), False{}} <> D.Took{} <> D.Put{D.Gate()} <>
        D.Got{D.Gate()} <> D.Gave{conn} <> D.Put{D.Mark()} <>
        D.Saw{D.Mark(), True{}} <> D.Took{} <> done}, Some{conn})
    : D.World & Maybe<&1, U32>}

# LAW: to go through the gate is to take it and give it back, and nothing else
law going_through_waits_for_the_gate_alone:
  for gate: Bool
  for mark: Bool
  for +others: Bool
  for done: List<&2, D.Deed>
  {D.through(D.World{gate, mark, others, done})
    == (D.World{Bool.not(others), False{}, others,
        D.Put{D.Gate()} <> D.Got{D.Gate()} <> done}, Unit{})
    : D.World & Unit}

# LAW: an emptying has the gate first and puts its mark then
law an_emptying_marks_itself_behind_the_gate:
  for gate: Bool
  for mark: Bool
  for others: Bool
  for done: List<&2, D.Deed>
  {D.shut(D.World{gate, mark, others, done})
    == (D.World{False{}, True{}, others,
        D.Put{D.Mark()} <> D.Got{D.Gate()} <> done}, Unit{})
    : D.World & Unit}

# LAW: and takes the mark back before it gives the gate up
law an_emptying_ends_its_mark_before_it_opens:
  for gate: Bool
  for mark: Bool
  for +others: Bool
  for done: List<&2, D.Deed>
  {D.reopen(D.World{gate, mark, others, done})
    == (D.World{Bool.not(others), False{}, others,
        D.Put{D.Gate()} <> D.Got{D.Mark()} <> done}, Unit{})
    : D.World & Unit}
