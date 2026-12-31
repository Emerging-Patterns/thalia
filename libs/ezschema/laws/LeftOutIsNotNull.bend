# A field that may be left out (`omittable`) is None when an object doesn't have
# it. One that it has is read as a field that has to be there is, whatever was
# sent: so a null is no way to leave it out, and it is told of where the shape
# takes none. Only `nullable` and `any` take one, by name or not. Its schema is
# its shape's, with nothing added: not required, and null only where the shape
# says so.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./defs/Nulls.bend as Nulls
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../src/json_schema.bend as J
import ../src/object.bend as Object

# LAW: left out, it is None
law left_out_none:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  {Check.field(S.Omittable{}, shape, way, None{}, input) == Check.Good{None{}}
    : Check.Read<Maybe<&2, S.Of(shape)>>}

# LAW: sent, it is read and told of as a field that has to be there
law sent_is_needed:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +input: Value.Json
  {Check.field(S.Omittable{}, shape, way, Some{value}, input)
    == Nulls.sent(S.Of(shape), Check.field(S.Needed{}, shape, way, Some{value}, input))
    : Check.Read<Maybe<&2, S.Of(shape)>>}

# LAW: so a null is refused, unless the shape takes one, in every shape that
# is declared right
law null_refused:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  for +takes: {Nulls.takes(shape) == False{} : Bool}
  for +proper: {Declared.proper(shape) == True{} : Bool}
  {Nulls.refused(Maybe<&2, S.Of(shape)>,
    Check.field(S.Omittable{}, shape, way, Some{Value.JNull{}}, input)) == True{} : Bool}

# LAW: its schema is the shape's, and it is not required
law schema_bare:
  for +refs: String
  for +name: String
  for +says: String
  for +of: S.Shape
  {J.json_schema(refs, S.record([S.Field{name, says, S.Omittable{}, of}]))
    == Json.obj([("type", Json.str("object")),
      ("properties", Value.JObj{Value.JPair{name,
        Object.extend(J.json_schema(refs, of), J.said(says)), Value.JNil{}}}),
      ("required", Json.arr(Nil{}))]) : Value.Json}
