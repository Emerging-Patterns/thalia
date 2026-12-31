# proofs of laws/TheWalIsBounded.bend
import Base
import ../src/pool.bend as Pool
import ../laws/TheWalIsBounded.bend as Laws

def Laws.after_an_emptying_at_the_limit(_size):
  {==}

def Laws.within_the_limit_back_to_it(size, due, under):
  %Equal.sym(Bool, U32.is_le(size, Pool.limit()), True{}, under) :
    {Bool.pick(U32, _, Pool.limit(), due) == Pool.limit() : U32}
  {==}

def Laws.at_the_limit_it_is_due(_size, there):
  there
