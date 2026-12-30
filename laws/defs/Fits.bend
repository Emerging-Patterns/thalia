# Whether the values of a route's inputs fit.
import Base
import 0x8c00037805e89daaefbdef662f8e859e/src/facts/defs/reads.bend as Reads
import 0x8c00037805e89daaefbdef662f8e859e/src/shape.bend as S
import ../../src/input.bend as I

# whether the values of all inputs fit
def fit.all(inputs: List<&2, I.Input>, values: I.Given(inputs)) -> Bool:
  match inputs values:
    case Nil{} _:
      True{}
    case Con{I.Input{_, S.Field{_, _, +presence, +shape}}, more}
      Tuple{value, others}:
      Bool.and(Reads.fit.held(presence, shape, value), fit.all(more, others))
