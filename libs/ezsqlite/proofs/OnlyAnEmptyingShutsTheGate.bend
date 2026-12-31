# proofs of laws/OnlyAnEmptyingShutsTheGate.bend
import Base
import ../laws/defs/Doors.bend as D
import ../laws/OnlyAnEmptyingShutsTheGate.bend as Laws

def Laws.a_look_with_no_emptying_takes_nothing(gate, others, done):
  {==}

def Laws.a_step_beside_a_look_keeps_its_turn(
  more,
  conn,
  gate,
  mark,
  others,
  done
):
  match mark:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.a_step_that_waited_keeps_its_turn(more, conn, gate, others, done):
  {==}

def Laws.going_through_waits_for_the_gate_alone(gate, mark, others, done):
  {==}

def Laws.an_emptying_marks_itself_behind_the_gate(gate, mark, others, done):
  {==}

def Laws.an_emptying_ends_its_mark_before_it_opens(gate, mark, others, done):
  {==}
