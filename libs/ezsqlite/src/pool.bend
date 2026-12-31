# What is pure of the connections of a database: one that writes, and some that
# only read.
import Base
import ./reply.bend as R
import ./query.bend as Q

# what is said of a change in a step that reads
def unwritable() -> String:
  "a reading step changes nothing: use Db.write for this query"

# a query of a step, unless it would change and the step only reads
def gated(
  -A: Data,
  writes: Bool,
  does: Q.Does,
  act: IO(R.Reply(A))
) -> IO(R.Reply(A)):
  match writes does:
    case False{} Q.Changes{}:
      IO.pure(R.Reply(A), Fail{R.Refusal{R.Other{}, unwritable()}})
    case _ _:
      act

# whose turn a step waits for: a writing step the writer's, a reading one a
# reader's
def lane(-A: Data, writes: Bool, writer: A, reader: A) -> A:
  match writes:
    case True{}:
      writer
    case False{}:
      reader

# how many readers a database gets of those asked for, by its journal's mode:
# only in WAL does a reader go on while another connection writes
def readers(mode: String, asked: U32) -> U32:
  Bool.pick(U32, String.eq(mode, "wal"), asked, 0)
