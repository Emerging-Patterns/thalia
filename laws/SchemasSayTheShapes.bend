# The JSON schema of each shape, word for word (JSON Schema 2020-12, which
# OpenAPI 3.1 takes over): the names of an `enum`, the bounds of a number, what
# is in a list, `anyOf` null for what may be null, and a `$ref` for a shape by
# name. That of a record is in laws/DocumentTellsTheInputs.bend.
#
# Partly proven: that such a schema takes exactly the values that are read. JSON
# Schema has no meaning in Bend to hold it against, so that is by reading this
# beside laws/ReadValuesFit.bend.
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ./defs/Schemas.bend as Defs
import ../src/number.bend as N
import ../src/shape.bend as S
import ../src/document.bend as D

# LAW: a text of some names has them for its `enum`
law names_said:
  for +names: List<&2, String>
  {D.schema(S.One{names}) == Json.obj([("type", Json.str("string")),
    ("enum", Json.arr_of(~String, ~Json.str, names))]) : Value.Json}

# LAW: a whole number has its bounds
law whole_said:
  for +low: U32
  for +high: U32
  ({D.schema(S.Whole{low, Some{high}})
      == Defs.whole(Some{N.digits(low)}, Some{N.digits(high)}) : Value.Json}
    & {D.schema(S.Whole{low, None{}}) == Defs.whole(Some{N.digits(low)}, None{})
      : Value.Json})

# LAW: so has one that may be below 0
law signed_said:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  {D.schema(S.Signed{low, high})
    == Defs.whole(Defs.digits_of(low), Defs.digits_of(high)) : Value.Json}

# LAW: a list says what is in it
law list_said:
  for +of: S.Shape
  {D.schema(S.Many{of}) == Json.obj([("type", Json.str("array")),
    ("items", D.schema(of))]) : Value.Json}

# LAW: what may be null is null or that
law nullable_said:
  for +of: S.Shape
  {D.schema(S.Opt{of}) == Json.obj([("anyOf", Json.arr([D.schema(of),
    Json.obj([("type", Json.str("null"))])]))]) : Value.Json}

# LAW: a shape by name is told of once, under `components`
law named_said:
  for +name: String
  for +of: S.Shape
  {D.schema(S.Named{name, of}) == Json.obj([("$ref",
    Json.str("#/components/schemas/" ++ name))]) : Value.Json}

# LAW: a text, a number and a flag are said by their type, and any value by
# nothing
law others_said:
  for +name: String
  ({D.typed(name) == Json.obj([("type", Json.str(name))]) : Value.Json}
    & ({D.schema(S.Str{}) == D.typed("string") : Value.Json}
      & ({D.schema(S.Dec{}) == D.typed("number") : Value.Json}
        & ({D.schema(S.Flag{}) == D.typed("boolean") : Value.Json}
          & {D.schema(S.Any{}) == Value.JObj{Value.JNil{}} : Value.Json}))))

# LAW: a field that may be missing is null or that, and one with a default says
# what that is
law default_said:
  for +name: String
  for +default: Value.Json
  ({D.shown(S.Optional{}, D.typed(name)) == Json.obj([("anyOf",
      Json.arr([D.typed(name), D.typed("null")]))]) : Value.Json}
    & {D.shown(S.Or{default}, D.typed(name)) == Json.obj([("type",
      Json.str(name)), ("default", default)]) : Value.Json})
