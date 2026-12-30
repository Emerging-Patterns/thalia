# Whether the values of a route's inputs fit.
import Base
import 0xa3bd90e7b67e3adaedd3d8710b548541/src/facts/defs/reads.bend as Reads
import 0xa3bd90e7b67e3adaedd3d8710b548541/src/shape.bend as S
import ../../src/input.bend as I

# whether the values of all inputs fit
def fit.all(inputs: List<&2, I.Input>, values: I.Given(inputs)) -> Bool:
  match inputs values:
    case Nil{} _:
      True{}
    case Con{I.Input{_, S.Field{_, _, +presence, +shape}}, more}
      Tuple{value, others}:
      Bool.and(Reads.fit.held(presence, shape, value), fit.all(more, others))
