# Whole numbers go below 0: `T.plus(20)` and `T.minus(20)` are that far from 0,
# 4294967295 at most either side, there is one 0, and a bound that is less than
# a number is less by its place on the line. None runs over: a number that is
# too far is told of, never taken for another
# (laws/ReadValuesFit.bend, laws/WrittenValuesReadBack.bend).
import Base
import ../main.bend as T
import ../src/number.bend as N

# LAW: `minus` and `plus` keep how far
law size_kept:
  for +size: U32
  ({T.size(T.minus(size)) == size : U32} & {T.size(T.plus(size)) == size : U32})

# LAW: only what is not 0 is below it
law below_zero:
  for +size: U32
  ({T.is_below(T.minus(size)) == Bool.not(U32.is_zero(size)) : Bool}
    & {T.is_below(T.plus(size)) == False{} : Bool})

# LAW: from 0 up, the less is the nearer
law less_above:
  for one: U32
  for two: U32
  {N.less(N.Plus{one}, N.Plus{two}) == U32.is_lt(one, two) : Bool}

# LAW: below it, the less is the farther
law less_below:
  for one: U32
  for two: U32
  {N.less(N.Minus{one}, N.Minus{two}) == U32.is_lt(two, one) : Bool}

# LAW: what is below 0 is less than what is not
law less_across:
  for one: U32
  for two: U32
  ({N.less(N.Minus{one}, N.Plus{two}) == True{} : Bool}
    & {N.less(N.Plus{one}, N.Minus{two}) == False{} : Bool})
