# Whether the values of a route's inputs fit.
import Base
import 0xcf2bebc73fe4bfb1b4ac1499c92cd7ef/src/facts/defs/reads.bend as Reads
import 0xcf2bebc73fe4bfb1b4ac1499c92cd7ef/src/shape.bend as S
import ../../src/input.bend as I

# whether the values of all inputs fit
def fit.all(inputs: List<&2, I.Input>, values: I.Given(inputs)) -> Bool:
  match inputs values:
    case Nil{} _:
      True{}
    case Con{I.Input{_, S.Field{_, _, +presence, +shape}}, more}
      Tuple{value, others}:
      Bool.and(Reads.fit.held(presence, shape, value), fit.all(more, others))
