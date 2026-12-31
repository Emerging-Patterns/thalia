# proofs of laws/SlowStepsLeaveAReader.bend
import Base
import ../src/pool.bend as Pool
import ../laws/SlowStepsLeaveAReader.bend as Laws
import 0x2fe213fc28ca43d961ca4769e2026d80/src/facts/bools.bend as Bools

# a number is below the next one
def below(+n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+n:
      below(n)

# no number is below zero, so one that is would make False be True
def none_below_zero(
  n: Nat,
  below: {Nat.is_lt(n, 0n) == True{} : Bool}
) -> {False{} == True{} : Bool}:
  match n:
    case 0n:
      below
    case 1n+_:
      below

def Laws.a_reader_is_left(more):
  below(1n+more)

def Laws.all_but_one_may_run(_more):
  {==}

def Laws.never_none(readers):
  match readers:
    case 0n:
      {==}
    case 1n+one:
      match one:
        case 0n:
          {==}
        case 1n+_:
          {==}

def Laws.with_one_or_none_it_is_one(readers, few):
  match readers:
    case 0n:
      {==}
    case 1n+one:
      match one:
        case 0n:
          {==}
        case 1n+more:
          Empty.absurd({1n+more == 1n : Nat},
            Bools.impossible(none_below_zero(more, few)))

def Laws.outside_wal_it_is_one(mode, asked, other):
  %Equal.sym(Bool, String.eq(mode, "wal"), False{}, other) :
    {Pool.slow(U32.to_nat(Bool.pick(U32, _, asked, 0))) == 1n : Nat}
  {==}
