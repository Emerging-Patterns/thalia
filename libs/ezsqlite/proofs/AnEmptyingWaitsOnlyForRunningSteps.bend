# proofs of laws/AnEmptyingWaitsOnlyForRunningSteps.bend
import Base
import ../laws/defs/Gate.bend as G
import ../laws/AnEmptyingWaitsOnlyForRunningSteps.bend as Laws

def Laws.a_step_behind_a_shut_gate_holds_no_reader(
  times,
  more,
  conn,
  then,
  done
):
  match times:
    case 0n:
      {==}
    case 1n+times:
      Laws.a_step_behind_a_shut_gate_holds_no_reader(times, more, conn, then,
        G.Awaited{} <> G.Gave{conn} <> G.Looked{False{}} <> G.Took{} <> done)

def Laws.a_writing_step_looks_at_no_gate(conn, looks, done):
  {==}

def Laws.no_turn_no_look(rounds, looks, done):
  match rounds:
    case 0n:
      {==}
    case 1n+_:
      {==}
