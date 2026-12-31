# proofs of laws/ClosingTakesOneFirst.bend
import Base
import ../src/pool.bend as Pool
import 0xc5e55043351cdf0f8efa120da1a9b207/src/facts/bools.bend as Bools
import ../laws/ClosingTakesOneFirst.bend as Laws

def Laws.a_close_takes_first_what_there_is_one_of(readers, marks):
  match readers:
    case 0n:
      {==}
    case 1n+more:
      Empty.absurd({Pool.slow(1n+more) == 1n : Nat}, Bools.impossible(Equal.sym(Bool, True{}, False{}, marks)))
