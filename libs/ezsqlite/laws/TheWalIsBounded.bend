# Reading steps that overlap without a pause keep SQLite from starting its WAL
# over, so it grows. From 64 MiB a writing step has it emptied: reading steps
# are held up, and the file cut to nothing. A try that fails (a reading step
# that goes on, or another program that reads the file) is made again 16 MiB
# later.
#
# These are the decisions. That the holding up and the emptying do what is said
# is SQLite's word and Bend's channels', and tested (tests/wal.bend).
import Base
import ../src/pool.bend as Pool

# LAW: after an emptying the next is due at the limit
law after_an_emptying_at_the_limit:
  for size: U32
  {Pool.tried(True{}, size) == Pool.limit() : U32}

# LAW: a WAL within the limit puts the next try back at the limit
law within_the_limit_back_to_it:
  for +size: U32
  for due: U32
  for +under: {U32.is_le(size, Pool.limit()) == True{} : Bool}
  {Pool.calm(size, due) == Pool.limit() : U32}

# LAW: a WAL that has reached the limit is emptied, when that is when it was due
law at_the_limit_it_is_due:
  for +size: U32
  for +there: {U32.is_ge(size, Pool.limit()) == True{} : Bool}
  {Pool.over(size, Pool.limit()) == True{} : Bool}
