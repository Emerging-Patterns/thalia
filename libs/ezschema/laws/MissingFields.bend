# A field that an object doesn't have is None when it is optional, its default
# when it has one, and told of when it has to be there; one that it has is what
# was written. A null in an optional field that may be null is that null, not a
# missing field: a change can clear what it could leave alone. In any other
# optional field a null is None.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../src/facts/defs/values.bend as Values
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/declared.bend as Declared

# LAW: a field that an object has is what ezjson gets for its name, and one that
# ezjson says it doesn't have is missing
law member_told:
  for value: Value.Json
  for +name: String
  {Check.member(value, name) == Bool.pick(Maybe<&2, Value.Json>,
    Json.has(value, name), Some{Json.get(value, name)}, None{})
    : Maybe<&2, Value.Json>}

# LAW: a missing optional is None
law missing_none:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  {Check.field(S.Optional{}, shape, way, None{}, input) == Check.Good{None{}}
    : Check.Read<Maybe<&2, S.Of(shape)>>}

# LAW: a missing one with a default is that default
law missing_default:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +fit: {Values.fit(shape, [value]) == True{} : Bool}
  for +plain: {Values.plain(shape, [value]) == True{} : Bool}
  {Check.field(S.Or{S.json(shape, value)}, shape, way, None{}, input)
    == Check.Good{value} : Check.Read<S.Of(shape)>}

# LAW: a missing one that has to be there is told of, by the way to it
law missing_told:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  {Check.field(S.Needed{}, shape, way, None{}, input)
    == Check.Wrong{[Check.missing(way, input)]} : Check.Read<S.Of(shape)>}

# LAW: one that is there is the value that was written
law there_read:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +fit: {Values.fit(shape, [value]) == True{} : Bool}
  for +plain: {Values.plain(shape, [value]) == True{} : Bool}
  {Check.field(S.Needed{}, shape, way, Some{S.json(shape, value)}, input)
    == Check.Good{value} : Check.Read<S.Of(shape)>}

# LAW: a null in an optional nullable is there, and none
law null_there:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  {Check.field(S.Optional{}, S.Opt{shape}, way, Some{Value.JNull{}}, input)
    == Check.Good{Some{None{}}}
    : Check.Read<Maybe<&2, Maybe<&2, S.Of(shape)>>>}

# LAW: and so is one in an optional nullable that has a name
law null_there_named:
  for +name: String
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  {Check.field(S.Optional{}, S.Named{name, S.Opt{shape}}, way,
    Some{Value.JNull{}}, input) == Check.Good{Some{None{}}}
    : Check.Read<Maybe<&2, Maybe<&2, S.Of(shape)>>>}

# LAW: a null in an optional of a shape that isn't nullable is None
law null_unset:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  for +plain: {S.nullable(shape) == False{} : Bool}
  {Check.field(S.Optional{}, shape, way, Some{Value.JNull{}}, input)
    == Check.Good{None{}} : Check.Read<Maybe<&2, S.Of(shape)>>}
