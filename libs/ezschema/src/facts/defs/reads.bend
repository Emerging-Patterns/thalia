# What is asked of a value that was read, and of what is told when none was.
import Base
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value
import ../../shape.bend as S
import ../../check.bend as Check
import ./values.bend as Values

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

# what is told of a field whose name is there twice
def repeated.in(+name: String, +at: Check.At) -> List<&2, Value.Json>:
  Check.repeated(Json.str(name) <> Check.way.of(at), Check.value.of(at), name)

# the errors a record's own field has; one that is no record has none of its
# own, its end says so
def lacking.in(
  +presence: S.Presence,
  +name: String,
  +at: Check.At
) -> List<&2, Value.Json>:
  +value = Check.value.of(at)
  Bool.pick(List<&2, Value.Json>, Json.is_obj(value),
    Check.lacking(presence, Json.str(name) <> Check.way.of(at),
      Check.member(value, name), value), Nil{})

# what of a record's own field there is to read
def given.in(
  +presence: S.Presence,
  +name: String,
  +at: Check.At
) -> List<&2, Check.At>:
  Check.given(presence, Json.str(name) <> Check.way.of(at),
    Check.member(Check.value.of(at), name))
