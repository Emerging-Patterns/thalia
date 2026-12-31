# The JSON schema of a shape (JSON Schema 2020-12).
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ./form.bend as Form
import ./number.bend as N
import ./shape.bend as S
import ./object.bend as Object

# these members, or none
def when(
  cond: Bool,
  members: List<&2, Object.Member()>
) -> List<&2, Object.Member()>:
  match cond:
    case True{}:
      members
    case False{}:
      Nil{}

# what something says of itself, unless it says nothing
def said(+says: String) -> List<&2, Object.Member()>:
  when(Bool.not(String.is_empty(says)), [("description", Json.str(says))])

# the schema of a type
def typed(name: String) -> Value.Json:
  Json.obj([("type", Json.str(name))])

# the schema of null or something else
def or.null(schema: Value.Json) -> Value.Json:
  Json.obj([("anyOf", Json.arr([schema, typed("null")]))])

# A bound of a number: its own, or else `reach`, how far a whole number goes,
# past which one is refused (check.bend). The reach is written out, not made of
# the U32: the checker would count up to it.
def bound(
  name: String,
  value: Maybe<&2, N.Int>,
  reach: String
) -> Object.Member():
  match value:
    case None{}:
      (name, Json.num(reach))
    case Some{value}:
      (name, Json.num(N.show(value)))

# the schema of a whole number
def integer(low: Maybe<&2, N.Int>, high: Maybe<&2, N.Int>) -> Value.Json:
  Object.object([("type", Json.str("integer")),
    bound("minimum", low, "-4294967295"),
    bound("maximum", high, "4294967295")])

# a number from 0 up, as a bound
def plus(value: Maybe<&2, U32>) -> Maybe<&2, N.Int>:
  match value:
    case None{}:
      None{}
    case Some{value}:
      Some{N.Plus{value}}

# whether it may be missing shows beside a schema, except that one that may is
# null or that, and one with something to stand in for it says what. It is given
# the presence its member is read by (`S.sent`): a shape that may be null says
# so itself, and null is said once
def shown(presence: S.Presence, schema: Value.Json) -> Value.Json:
  match presence:
    case S.Needed{}:
      schema
    case S.Optional{}:
      or.null(schema)
    case S.Or{value}:
      Object.extend(schema, [("default", value)])
    case S.Omittable{}:
      schema

# whether a field has to be there
def is_needed(presence: S.Presence) -> Bool:
  match presence:
    case S.Needed{}:
      True{}
    case _:
      False{}

# the texts of an array with one more before them, or not
def ahead(cond: Bool, name: String, names: Value.Json) -> Value.Json:
  match cond names:
    case True{} Value.JArr{names}:
      Value.JArr{Value.JCons{Json.str(name), names}}
    case _ names:
      names

# a record's schema with one more field at its start
def with.field(
  +name: String,
  needed: Bool,
  schema: Value.Json,
  +rest: Value.Json
) -> Value.Json:
  Json.obj([("type", Json.str("object")),
    ("properties", S.put(name, [schema], Json.get(rest, "properties"))),
    ("required", ahead(needed, name, Json.get(rest, "required")))])

# the schema of a text of a form
def formed(form: Form.Form) -> Value.Json:
  match form:
    case Form.Length{low, high}:
      Json.obj([("type", Json.str("string")), ("minLength", Json.num(N.digits(low))),
        ("maxLength", Json.num(N.digits(high)))])
    case Form.DateTime{}:
      Json.obj([("type", Json.str("string")), ("format", Json.str("date-time"))])

# The JSON schema of a shape. One by name is a `$ref`: `refs` and its name, where
# `named` has it.
def json_schema(+refs: String, shape: S.Shape) -> Value.Json:
  match shape:
    case S.Str{}:
      typed("string")
    case S.One{names}:
      Json.obj([("type", Json.str("string")),
        ("enum", Json.arr_of(~String, ~Json.str, names))])
    case S.Formed{form}:
      formed(form)
    case S.Whole{low, high}:
      integer(Some{N.Plus{low}}, plus(high))
    case S.Signed{low, high}:
      integer(low, high)
    case S.Dec{}:
      typed("number")
    case S.Flag{}:
      typed("boolean")
    case S.Many{of}:
      Json.obj([("type", Json.str("array")), ("items", json_schema(refs, of))])
    case S.Opt{of}:
      or.null(json_schema(refs, of))
    case S.Named{name, _}:
      Json.obj([("$ref", Json.str(refs ++ name))])
    case S.Strict{of}:
      Object.extend(json_schema(refs, of), [("additionalProperties", Json.bool(False{}))])
    case S.Dict{of}:
      Json.obj([("type", Json.str("object")), ("additionalProperties", json_schema(refs, of))])
    case S.Obj{}:
      Json.obj([("type", Json.str("object")),
        ("additionalProperties", Json.bool(True{}))])
    case S.Any{}:
      Json.obj(Nil{})
    case S.End{}:
      Json.obj([("type", Json.str("object")), ("properties", Json.obj(Nil{})),
        ("required", Json.arr(Nil{}))])
    case S.Row{name, says, +presence, +of, rest}:
      with.field(name, is_needed(presence),
        Object.extend(shown(S.sent(presence, of), json_schema(refs, of)),
          said(says)),
        json_schema(refs, rest))

# the named shapes in a shape, each with its schema
def named(+refs: String, shape: S.Shape) -> List<&2, Object.Member()>:
  match shape:
    case S.Many{of}:
      named(refs, of)
    case S.Opt{of}:
      named(refs, of)
    case S.Named{name, +of}:
      (name, json_schema(refs, of)) <> named(refs, of)
    case S.Strict{of}:
      named(refs, of)
    case S.Dict{of}:
      named(refs, of)
    case S.Row{_, _, _, of, rest}:
      List.append(&2, Object.Member(), named(refs, of), named(refs, rest))
    case _:
      Nil{}
