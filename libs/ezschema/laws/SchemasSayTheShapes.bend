# The JSON schema of each shape, word for word (JSON Schema 2020-12): the names
# of an `enum`, a text's `minLength` and `maxLength` or its `format`, the bounds of a whole number (both, always: one
# that has none of
# its own has how far a number goes, 4294967295, so a schema promises no more
# than is read), what is in a list, the values of a map as its `additionalProperties`,
# `anyOf` null for what
# may be null, said once also where the field that holds it may be missing, a
# record's fields with those that have to be there as `required`,
# and a `$ref` for a shape by name, which is described once, wherever `refs`
# says.
#
# Partly proven: that such a schema takes exactly the values that are read. JSON
# Schema has no meaning in Bend to hold it against, so that is by reading this
# beside laws/ReadValuesFit.bend.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ./defs/Schemas.bend as Defs
import ../src/number.bend as N
import ../src/shape.bend as S
import ../src/json_schema.bend as J
import ../src/object.bend as Object
import ../main.bend as E
import ../src/facts/defs/objects.bend as Objects
import ../src/facts/defs/schemas.bend as Records

# LAW: a text of some names has them for its `enum`
law names_said:
  for +refs: String
  for +names: List<&2, String>
  {J.json_schema(refs, S.One{names}) == Json.obj([("type", Json.str("string")),
    ("enum", Json.arr_of(~String, ~Json.str, names))]) : Value.Json}

# LAW: a text of a length is a string with `minLength` and `maxLength`
law length_said:
  for +refs: String
  for +low: U32
  for +high: U32
  {J.json_schema(refs, E.text.between(low, high)) == Json.obj([("type", Json.str("string")),
    ("minLength", Json.num(N.digits(low))), ("maxLength", Json.num(N.digits(high)))]) : Value.Json}

# LAW: a date-time is a string of that format
law date_time_said:
  for +refs: String
  {J.json_schema(refs, E.date_time())
    == Json.obj([("type", Json.str("string")), ("format", Json.str("date-time"))]) : Value.Json}

# LAW: a whole number has its bounds
law whole_said:
  for +refs: String
  for +low: U32
  for +high: U32
  ({J.json_schema(refs, S.Whole{low, Some{high}})
      == Defs.whole(Some{N.digits(low)}, Some{N.digits(high)}) : Value.Json}
    & {J.json_schema(refs, S.Whole{low, None{}})
      == Defs.whole(Some{N.digits(low)}, Some{"4294967295"}) : Value.Json})

# LAW: so has one that may be below 0
law signed_said:
  for +refs: String
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  {J.json_schema(refs, S.Signed{low, high})
    == Defs.whole(Some{Defs.digits_or(low, "-4294967295")},
      Some{Defs.digits_or(high, "4294967295")}) : Value.Json}

# LAW: a list says what is in it
law list_said:
  for +refs: String
  for +of: S.Shape
  {J.json_schema(refs, S.Many{of}) == Json.obj([("type", Json.str("array")),
    ("items", J.json_schema(refs, of))]) : Value.Json}

# LAW: a map is an object whose other properties have the schema of its values
law map_said:
  for +refs: String
  for +of: S.Shape
  {J.json_schema(refs, S.Dict{of}) == Json.obj([("type", Json.str("object")),
    ("additionalProperties", J.json_schema(refs, of))]) : Value.Json}

# LAW: what may be null is null or that
law nullable_said:
  for +refs: String
  for +of: S.Shape
  {J.json_schema(refs, S.Opt{of}) == Json.obj([("anyOf",
    Json.arr([J.json_schema(refs, of), Json.obj([("type", Json.str("null"))])]))])
    : Value.Json}

# LAW: a shape by name is told of by its name, where `refs` says
law named_said:
  for +refs: String
  for +name: String
  for +of: S.Shape
  {J.json_schema(refs, S.Named{name, of}) == Json.obj([("$ref",
    Json.str(refs ++ name))]) : Value.Json}

# LAW: a text, a number and a flag are said by their type, and any value by
# nothing
law others_said:
  for +refs: String
  for +name: String
  ({J.typed(name) == Json.obj([("type", Json.str(name))]) : Value.Json}
    & ({J.json_schema(refs, S.Str{}) == J.typed("string") : Value.Json}
      & ({J.json_schema(refs, S.Dec{}) == J.typed("number") : Value.Json}
        & ({J.json_schema(refs, S.Flag{}) == J.typed("boolean") : Value.Json}
          & {J.json_schema(refs, S.Any{}) == Value.JObj{Value.JNil{}}
            : Value.Json}))))

# LAW: an object of any members says that it takes them
law object_said:
  for +refs: String
  {J.json_schema(refs, S.Obj{}) == Json.obj([("type", Json.str("object")),
    ("additionalProperties", Json.bool(True{}))]) : Value.Json}

# LAW: a field that may be missing is null or that, and one with a default says
# what that is
law default_said:
  for +name: String
  for +default: Value.Json
  ({J.shown(S.Optional{}, J.typed(name)) == Json.obj([("anyOf",
      Json.arr([J.typed(name), J.typed("null")]))]) : Value.Json}
    & {J.shown(S.Or{default}, J.typed(name)) == Json.obj([("type",
      Json.str(name)), ("default", default)]) : Value.Json})

# LAW: a field that may be missing and whose shape may be null says null once:
# its schema is the shape's, which has it
law null_once:
  for +refs: String
  for +name: String
  for +says: String
  for +of: S.Shape
  for +null: {S.nullable(of) == True{} : Bool}
  {J.json_schema(refs, S.record([S.Field{name, says, S.Optional{}, of}]))
    == Json.obj([("type", Json.str("object")),
      ("properties", Value.JObj{Value.JPair{name,
        Object.extend(J.json_schema(refs, of), J.said(says)), Value.JNil{}}}),
      ("required", Json.arr(Nil{}))]) : Value.Json}

# LAW: one whose shape may not be null has it added
law null_added:
  for +refs: String
  for +name: String
  for +says: String
  for +of: S.Shape
  for +plain: {S.nullable(of) == False{} : Bool}
  {J.json_schema(refs, S.record([S.Field{name, says, S.Optional{}, of}]))
    == Json.obj([("type", Json.str("object")),
      ("properties", Value.JObj{Value.JPair{name,
        Object.extend(J.or.null(J.json_schema(refs, of)), J.said(says)),
        Value.JNil{}}}),
      ("required", Json.arr(Nil{}))]) : Value.Json}

# LAW: only a field that has to be there is needed: not an optional, nor one with
# a default
law needed_is:
  for value: Value.Json
  ({J.is_needed(S.Needed{}) == True{} : Bool}
    & ({J.is_needed(S.Optional{}) == False{} : Bool}
      & {J.is_needed(S.Or{value}) == False{} : Bool}))

# LAW: a record has its fields as its properties, in their order, those that are
# needed as required, and no others
law record_told:
  for +refs: String
  for +fields: List<&2, S.Field>
  {J.json_schema(refs, S.record(fields))
    == Records.record_of(refs, fields, Value.JNil{}) : Value.Json}

# LAW: the shapes by name in a shape are all there, each by its name
law named_there:
  for +refs: String
  for +shape: S.Shape
  {Objects.keys(J.named(refs, shape)) == Records.names_in(shape)
    : List<&2, String>}

# LAW: with its schema, before those that are in it
law named_described:
  for +refs: String
  for +name: String
  for +of: S.Shape
  {J.named(refs, S.Named{name, of})
    == (name, J.json_schema(refs, of)) <> J.named(refs, of)
    : List<&2, Sigma<&2, &2, String, _ => Value.Json>>}
