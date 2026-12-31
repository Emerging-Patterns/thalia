# proofs of laws/ReadingStepsChangeNothing.bend
import Base
import ../src/query.bend as Q
import ../laws/ReadingStepsChangeNothing.bend as Laws

def Laws.a_change_in_a_reading_step_is_refused(_A, _act):
  {==}

def Laws.a_writing_step_runs_all(_A, does, _act):
  match does:
    case Q.Reads{}:
      {==}
    case Q.Changes{}:
      {==}

def Laws.a_reading_step_runs_reads(_A, _act):
  {==}
