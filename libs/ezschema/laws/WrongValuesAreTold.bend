# When JSON is not read as a value, it is told what is wrong with it; and
# nothing is told of what was read. What is wrong in two places is told of
# both. What is no list is not read as one.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../src/facts/defs/reads.bend as Defs
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/declared.bend as Declared

# LAW: something is told of whatever is not read
law wrong_told:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +errors: List<&2, Value.Json>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +wrong: {Check.read(shape, ats) == Check.Wrong{errors}
    : Check.Read<List<&2, S.Of(shape)>>}
  {Defs.told(errors) == True{} : Bool}

# LAW: of two that are wrong, both are told, in their order
law both_told:
  for -A: Data
  for -B: Data
  for one: List<&2, Value.Json>
  for two: List<&2, Value.Json>
  {Check.both(A, B, Check.Wrong{one}, Check.Wrong{two})
    == Check.Wrong{List.append(&2, Value.Json, one, two)}
    : Check.Read<Sigma<&2, &2, A, _ => B>>}

# LAW: where a list should be, no value is read of what is none, and something
# is told
law no_list_told:
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +other: {Json.is_arr(value) == False{} : Bool}
  {Defs.sound(List<&2, List<&2, S.Of(of)>>, _values => False{},
    Check.read(S.Many{of}, [Check.At{way, value}])) == True{} : Bool}
