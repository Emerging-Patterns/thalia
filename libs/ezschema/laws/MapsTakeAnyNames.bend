# A map (`map`) is an object whose names are not known beforehand, with values
# of one shape. Each member's value is read by that shape, and what is wrong
# with it is told at the way to its name, in the object's order. A name that
# comes more than once is refused: after what is wrong with the values, the
# second member of each such name is told of, as `duplicate_forbidden`. A map
# that is read has no name twice, so a value with a name twice, however it was
# made, is not one that fits. What is no object is told that it should be one.
#
# The names are the client's, so comparing each with each other one would take
# time by the square of what it sends. More than 16 are looked up in a set
# (src/names.bend), which is shown here to find what comparing them finds; the
# time it takes is measured, not proven.
#
# also rests on: laws/WrittenValuesReadBack.bend, so what is written of a map
# that fits is read back as it; laws/ReadValuesFit.bend, so what is read fits;
# laws/SchemasSayTheShapes.bend for its schema
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../src/dict.bend as Dict

# LAW: the repeats that are found are those that comparing the names one by one
# finds (`Dict.plain`), however many there are
law sets_compare:
  for +members: List<&2, Dict.Member()>
  {Dict.twice(members) == Dict.plain(members, Dict.Passed{Nil{}, Nil{}, Nil{}})
    : List<&2, Dict.Member()>}

# LAW: there is none when no name comes twice
law once_none:
  for +members: List<&2, Dict.Member()>
  for +once: {Declared.distinct(S.keys(Value.Json, members)) == True{} : Bool}
  {Dict.twice(members) == Nil{} : List<&2, Dict.Member()>}

# LAW: and only then
law none_once:
  for +members: List<&2, Dict.Member()>
  for +none: {Dict.twice(members) == Nil{} : List<&2, Dict.Member()>}
  {Declared.distinct(S.keys(Value.Json, members)) == True{} : Bool}

# LAW: what is wrong with a map is what is wrong with its values, each at its
# name, and then its repeats
law map_tells:
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +object: {Json.is_obj(value) == True{} : Bool}
  {Check.errors.of(List<&2, S.Of(S.Dict{of})>, Check.read(S.Dict{of}, [Check.At{way, value}]))
    == List.append(&2, Value.Json,
      Check.errors.of(List<&2, S.Of(of)>, Check.read(of, Check.entries(Json.members(value), way))),
      Check.doubled(Dict.twice(Json.members(value)), way))
    : List<&2, Value.Json>}

# LAW: what is no object is told that, and nothing else
law not_object:
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +other: {Json.is_obj(value) == False{} : Bool}
  {Check.read(S.Dict{of}, [Check.At{way, value}])
    == Check.Wrong{[Check.wrong("dict_type", way, "Input should be a valid dictionary", value, Nil{})]}
    : Check.Read<List<&2, S.Of(S.Dict{of})>>}

# LAW: a map that is read has no name twice
law read_once:
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +got: S.Of(S.Dict{of})
  for +read: {Check.read(S.Dict{of}, [Check.At{way, value}]) == Check.Good{[got]}
    : Check.Read<List<&2, S.Of(S.Dict{of})>>}
  {Declared.distinct(S.keys(S.Of(of), got)) == True{} : Bool}
