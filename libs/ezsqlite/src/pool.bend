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

# how long the WAL may get before reading steps are held up to empty it: 64 MiB
def limit() -> U32:
  67108864

# whether a WAL of this size is to be emptied, when the next try is due at `due`
def over(size: U32, due: U32) -> Bool:
  U32.is_ge(size, due)

# when the next try is due, after one that emptied the WAL or didn't: at the
# limit again, or a quarter of the limit further on
def tried(emptied: Bool, +size: U32) -> U32:
  match emptied:
    case True{}:
      limit()
    case False{}:
      U32.add(U32.min(size, 4278190079), 16777216)

# and without one: a WAL that is within the limit again puts it back there
def calm(+size: U32, due: U32) -> U32:
  Bool.pick(U32, U32.is_le(size, limit()), limit(), due)

# how many readers a database gets of those asked for, by its journal's mode:
# only in WAL does a reader go on while another connection writes
def readers(mode: String, asked: U32) -> U32:
  Bool.pick(U32, String.eq(mode, "wal"), asked, 0)

# how many marked steps run at once beside this many readers: all of them but
# one, so that a step that isn't marked has one, and one at the least
def slow(readers: Nat) -> Nat:
  match readers:
    case 0n:
      1n
    case 1n+one:
      match one:
        case 0n:
          1n
        case 1n+more:
          1n+more

# whether close takes the writer's turn before the marked steps' turns. Without
# readers those steps wait for the writer's, so they go first
def writer_first(readers: Nat) -> Bool:
  match readers:
    case 0n:
      False{}
    case 1n+_:
      True{}

# how many emptyings of the WAL a step stands aside for: a reading one for a
# million, a writing one for none, as it is the writer that empties
def rounds(reader: Bool) -> Nat:
  match reader:
    case True{}:
      1000000n
    case False{}:
      0n
