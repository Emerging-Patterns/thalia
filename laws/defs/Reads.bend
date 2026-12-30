# What is asked of a value that was read, and of what is told when none was.
import Base
import ezjson@1.8.0.0/src/value.bend as Value
import ../../src/shape.bend as S
import ../../src/check.bend as Check
import ../../src/input.bend as I
import ./Values.bend as Values

# whether anything is told
def told(errors: List<&2, Value.Json>) -> Bool:
  match errors:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

# whether a value that was read is as it should be, and something is told when
# none was
def sound(-A: Data, ok: A -> Bool, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{value}:
      ok(value)
    case Check.Wrong{errors}:
      told(errors)

# whether there are as many values as there was JSON for them
def as_many(-A: Data, ats: List<&2, Check.At>, values: List<&2, A>) -> Bool:
  match ats values:
    case Nil{} Nil{}:
      True{}
    case Con{_, ats} Con{_, values}:
      as_many(A, ats, values)
    case _ _:
      False{}

# whether a field's value fits its shape
def fit.held(
  +presence: S.Presence,
  +shape: S.Shape,
  value: S.Held(presence, S.Of(shape))
) -> Bool:
  Values.fit(shape, S.held(presence, S.Of(shape), value))

# whether the values of all inputs fit
def fit.all(inputs: List<&2, I.Input>, values: I.Given(inputs)) -> Bool:
  match inputs values:
    case Nil{} _:
      True{}
    case Con{I.Input{_, S.Field{_, _, +presence, +shape}}, more}
      Tuple{value, others}:
      Bool.and(fit.held(presence, shape, value), fit.all(more, others))
