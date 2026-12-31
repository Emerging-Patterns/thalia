# A query that is declared to change is refused in a step that reads, and nothing
# is said to SQLite for it. Every other query is run as it is.
#
# That a query is declared as what it does is trusted to SQLite: a reader's
# connection has `query_only` on besides (main.bend).
import Base
import ../src/reply.bend as R
import ../src/query.bend as Q
import ../src/pool.bend as Pool

# LAW: whatever would be done, a change in a reading step is only refused
law a_change_in_a_reading_step_is_refused:
  for -A: Data
  for act: IO(R.Reply(A))
  {Pool.gated(A, False{}, Q.Changes{}, act)
    == IO.pure(R.Reply(A),
      Fail{R.Refusal{R.Other{}, Pool.unwritable()}}) : IO(R.Reply(A))}

# LAW: a writing step runs every query
law a_writing_step_runs_all:
  for -A: Data
  for does: Q.Does
  for act: IO(R.Reply(A))
  {Pool.gated(A, True{}, does, act) == act : IO(R.Reply(A))}

# LAW: a reading step runs every query that reads
law a_reading_step_runs_reads:
  for -A: Data
  for act: IO(R.Reply(A))
  {Pool.gated(A, False{}, Q.Reads{}, act) == act : IO(R.Reply(A))}
