# How many steps that `Db.read_slow` marks may run at once: one fewer than the
# database has readers, so a step that isn't marked always has a reader left.
# It is never none: with one reader, or with none, it is one, and then nothing is
# left. A database that is not in WAL has no readers (laws/ReadersNeedWal.bend),
# so there the marked steps run one at a time.
#
# That no more than that number run at once is main.bend's: a channel holds
# that many turns, and each marked step has one while it runs (tests/turns.bend).
#
# also rests on: laws/ReadersNeedWal.bend
import Base
import ../src/pool.bend as Pool

# LAW: with two readers or more, fewer marked steps run than there are readers
law a_reader_is_left:
  for more: Nat
  {Nat.is_lt(Pool.slow(2n+more), 2n+more) == True{} : Bool}

# LAW: and no fewer than one short of all of them
law all_but_one_may_run:
  for more: Nat
  {Pool.slow(2n+more) == 1n+more : Nat}

# LAW: one marked step may always run
law never_none:
  for readers: Nat
  {Nat.is_lt(0n, Pool.slow(readers)) == True{} : Bool}

# LAW: with one reader or none it is one, which leaves no reader
law with_one_or_none_it_is_one:
  for +readers: Nat
  for +few: {Nat.is_lt(readers, 2n) == True{} : Bool}
  {Pool.slow(readers) == 1n : Nat}

# LAW: outside WAL it is one, however many readers were asked for
law outside_wal_it_is_one:
  for +mode: String
  for +asked: U32
  for +other: {String.eq(mode, "wal") == False{} : Bool}
  {Pool.slow(U32.to_nat(Pool.readers(mode, asked))) == 1n : Nat}
