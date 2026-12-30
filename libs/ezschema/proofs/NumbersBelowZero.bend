# proofs of laws/NumbersBelowZero.bend
import Base
import ../laws/NumbersBelowZero.bend as Laws
import ../main.bend as E
import ../src/number.bend as N
import ../src/facts/text.bend as Text

# how far `minus` is, once it is named whether it is 0
law size_same:
  for +size: U32
  for +zero: Bool
  for +ee: {U32.is_eq(size, 0) == zero : Bool}
  {E.size(Bool.pick(N.Int, zero, N.Plus{0}, N.Minus{size})) == size : U32}

def size_same(size, zero, ee):
  match zero:
    case True{}:
      Equal.sym(U32, size, 0, Text.number_equal(size, 0, ee))
    case False{}:
      {==}

# whether `minus` is below 0, once it is named whether it is 0
law below_not:
  for +size: U32
  for +zero: Bool
  {E.is_below(Bool.pick(N.Int, zero, N.Plus{0}, N.Minus{size}))
    == Bool.not(zero) : Bool}

def below_not(size, zero):
  match zero:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.size_kept(size):
  (size_same(size, U32.is_zero(size), {==}), {==})

def Laws.below_zero(size):
  (below_not(size, U32.is_zero(size)), {==})

def Laws.less_above(_one, _two):
  {==}

def Laws.less_below(_one, _two):
  {==}

def Laws.less_across(_one, _two):
  ({==}, {==})
