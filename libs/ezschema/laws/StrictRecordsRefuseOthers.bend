# A strict record (`record.strict`) has no member but its fields'. An object
# that has no other is read and told of just as the record would read it, and
# one that has others is refused: after what is wrong with its fields, each
# member that no field is named after is told of, in the object's order, at the
# way to it, as `extra_forbidden`. That is so wherever it stands. The record it
# was made of is as it was: it lets such members pass. What a strict record
# reads had none of them. Its schema is the record's with
# "additionalProperties": false.
#
# also rests on: laws/QuickReadingIsReading.bend and laws/WalkedIsReading.bend,
# so both quick ways of reading answer the same. Octets are not walked into a
# strict record: a body that has one is read through its JSON value.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../src/json_schema.bend as J
import ../src/object.bend as Object

# LAW: with no other member, a strict record is read as the record
law others_none:
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +known: {Check.known(value, Declared.names(of)) == True{} : Bool}
  {Check.read(S.Strict{of}, [Check.At{way, value}])
    == Check.cons(S.Of(of), Check.first(S.Of(of), Check.read(of, [Check.At{way, value}])),
      Check.Good{Nil{}})
    : Check.Read<List<&2, S.Of(of)>>}

# LAW: a member that no field is named after is told of first, at the way to it
law stray_told:
  for +key: String
  for +value: Value.Json
  for +more: Value.Json
  for +names: List<&2, String>
  for +way: List<&2, Value.Json>
  for +stray: {Declared.has(key, names) == False{} : Bool}
  {Check.strays(Value.JObj{Value.JPair{key, value, more}}, names, way)
    == Check.wrong("extra_forbidden", Json.str(key) <> way, "Extra inputs are not permitted",
      value, Nil{}) <> Check.strays.in(more, names, way)
    : List<&2, Value.Json>}

# LAW: a field's member is not told of
law field_passes:
  for +key: String
  for +value: Value.Json
  for +more: Value.Json
  for +names: List<&2, String>
  for +way: List<&2, Value.Json>
  for +field: {Declared.has(key, names) == True{} : Bool}
  {Check.strays(Value.JObj{Value.JPair{key, value, more}}, names, way)
    == Check.strays.in(more, names, way) : List<&2, Value.Json>}

# LAW: what is wrong is what the record tells, and then each other member
law others_told:
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +other: {Check.known(value, Declared.names(of)) == False{} : Bool}
  {Check.read(S.Strict{of}, [Check.At{way, value}])
    == Check.cons(S.Of(of), Check.also(S.Of(of),
      Check.first(S.Of(of), Check.read(of, [Check.At{way, value}])),
      Check.strays(value, Declared.names(of), way)), Check.Good{Nil{}})
    : Check.Read<List<&2, S.Of(of)>>}

# LAW: what a strict record reads had no member of no field
law read_had_none:
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +got: S.Of(of)
  for +read: {Check.strict(S.Of(of), Check.first(S.Of(of), Check.read(of, [Check.At{way, value}])),
      Declared.names(of), Check.At{way, value}) == Check.Good{got}
    : Check.Read<S.Of(of)>}
  {Check.known(value, Declared.names(of)) == True{} : Bool}

# LAW: its schema is the record's, closed
law schema_closed:
  for +refs: String
  for +of: S.Shape
  {J.json_schema(refs, S.Strict{of})
    == Object.extend(J.json_schema(refs, of), [("additionalProperties", Json.bool(False{}))])
    : Value.Json}
