# The OpenAPI 3.1 document of a list of routes.
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ./number.bend as N
import ./shape.bend as S
import ./input.bend as I
import ./declared.bend as Declared

# a route as it is told of
type Doc is Data:
  Doc{verb: String, path: String, id: String, says: String,
    inputs: List<&2, I.Input>, status: U32, answer: S.Shape}

# a member of an object: its name and its value
def Member() -> Data:
  Sigma<&2, &2, String, _ => Value.Json>

# --- objects ---

# members with one more before them, or not
def cell(
  had: Bool,
  name: String,
  value: Value.Json,
  more: Value.Json
) -> Value.Json:
  match had:
    case True{}:
      more
    case False{}:
      Value.JPair{name, value, more}

# members in this order, but for those of a name there has been
def cells(members: List<&2, Member()>, +had: List<&2, String>) -> Value.Json:
  match members:
    case Nil{}:
      Value.JNil{}
    case Con{(+name, value), more}:
      cell(Declared.has(name, had), name, value, cells(more, name <> had))

# an object of members in this order; a later one of the same name is left out
def object(members: List<&2, Member()>) -> Value.Json:
  Value.JObj{cells(members, Nil{})}

# these members, or none
def when(cond: Bool, members: List<&2, Member()>) -> List<&2, Member()>:
  match cond:
    case True{}:
      members
    case False{}:
      Nil{}

# what something says of itself, unless it says nothing
def said(+says: String) -> List<&2, Member()>:
  when(Bool.not(String.is_empty(says)), [("description", Json.str(says))])

# members with these after them
def ending(members: Value.Json, more: Value.Json) -> Value.Json:
  match members:
    case Value.JPair{name, value, rest}:
      Value.JPair{name, value, ending(rest, more)}
    case _:
      more

# a schema with more members at its end
def extend(schema: Value.Json, more: List<&2, Member()>) -> Value.Json:
  match schema:
    case Value.JObj{members}:
      Value.JObj{ending(members, cells(more, Nil{}))}
    case schema:
      schema

# --- schemas ---

# the schema of a type
def typed(name: String) -> Value.Json:
  Json.obj([("type", Json.str(name))])

# the schema of null or something else
def or.null(schema: Value.Json) -> Value.Json:
  Json.obj([("anyOf", Json.arr([schema, typed("null")]))])

# a bound of a number, when it has one
def bound(name: String, value: Maybe<&2, N.Int>) -> List<&2, Member()>:
  match value:
    case None{}:
      Nil{}
    case Some{value}:
      [(name, Json.num(N.show(value)))]

# the schema of a whole number
def integer(low: Maybe<&2, N.Int>, high: Maybe<&2, N.Int>) -> Value.Json:
  object(("type", Json.str("integer")) <> List.append(&2, Member(),
    bound("minimum", low), bound("maximum", high)))

# a number from 0 up, as a bound
def plus(value: Maybe<&2, U32>) -> Maybe<&2, N.Int>:
  match value:
    case None{}:
      None{}
    case Some{value}:
      Some{N.Plus{value}}

# whether it may be missing shows beside a schema, except that one that may is
# null or that, and one with something to stand in for it says what
def shown(presence: S.Presence, schema: Value.Json) -> Value.Json:
  match presence:
    case S.Needed{}:
      schema
    case S.Optional{}:
      or.null(schema)
    case S.Or{value}:
      extend(schema, [("default", value)])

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

# the JSON schema of a shape
def schema(shape: S.Shape) -> Value.Json:
  match shape:
    case S.Str{}:
      typed("string")
    case S.One{names}:
      Json.obj([("type", Json.str("string")),
        ("enum", Json.arr_of(~String, ~Json.str, names))])
    case S.Whole{low, high}:
      integer(Some{N.Plus{low}}, plus(high))
    case S.Signed{low, high}:
      integer(low, high)
    case S.Dec{}:
      typed("number")
    case S.Flag{}:
      typed("boolean")
    case S.Many{of}:
      Json.obj([("type", Json.str("array")), ("items", schema(of))])
    case S.Opt{of}:
      or.null(schema(of))
    case S.Named{name, _}:
      Json.obj([("$ref", Json.str("#/components/schemas/" ++ name))])
    case S.Obj{}:
      Json.obj([("type", Json.str("object")),
        ("additionalProperties", Json.bool(True{}))])
    case S.Any{}:
      Json.obj(Nil{})
    case S.End{}:
      Json.obj([("type", Json.str("object")), ("properties", Json.obj(Nil{})),
        ("required", Json.arr(Nil{}))])
    case S.Row{name, says, +presence, of, rest}:
      with.field(name, is_needed(presence),
        extend(shown(presence, schema(of)), said(says)), schema(rest))

# the named shapes in a shape, each with its schema
def named(shape: S.Shape) -> List<&2, Member()>:
  match shape:
    case S.Many{of}:
      named(of)
    case S.Opt{of}:
      named(of)
    case S.Named{name, +of}:
      (name, schema(of)) <> named(of)
    case S.Row{_, _, _, of, rest}:
      List.append(&2, Member(), named(of), named(rest))
    case _:
      Nil{}

# --- operations ---

# what is wrong with a request, in the answer to it: `loc` is the way to it, in
# names and numbers
def refusal() -> S.Shape:
  S.Named{"HTTPValidationError", S.record([S.Field{"detail", "", S.Needed{},
    S.Many{S.Named{"ValidationError", S.record([
      S.Field{"type", "", S.Needed{}, S.Str{}},
      S.Field{"loc", "", S.Needed{}, S.Many{S.Any{}}},
      S.Field{"msg", "", S.Needed{}, S.Str{}},
      S.Field{"input", "", S.Needed{}, S.Any{}},
      S.Field{"ctx", "", S.Optional{}, S.Obj{}}])}}}])}

# something in JSON of this schema
def content(schema: Value.Json) -> Member():
  ("content",
    Json.obj([("application/json", Json.obj([("schema", schema)]))]))

# an answer: its status, what it is and its shape
def answered(status: String, says: String, shape: S.Shape) -> Member():
  (status, object([("description", Json.str(says)), content(schema(shape))]))

# an input that is not in the body
def parameter(place: I.Place, field: S.Field) -> Value.Json:
  match field:
    case S.Field{name, says, +presence, shape}:
      extend(Json.obj([("name", Json.str(name)),
        ("in", Json.str(I.place.name(place))),
        ("required", Json.bool(is_needed(presence))),
        ("schema", shown(presence, schema(shape)))]), said(says))

# those that are not in the body
def parameters(inputs: List<&2, I.Input>) -> List<&2, Value.Json>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{I.Input{+place, field}, more}:
      I.with(Value.Json, Bool.not(I.same(place, I.Body{})),
        parameter(place, field), parameters(more))

# what is in the body
def bodies(inputs: List<&2, I.Input>) -> List<&2, S.Field>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{I.Input{place, field}, more}:
      I.with(S.Field, I.same(place, I.Body{}), field, bodies(more))

# a body with these members and no others
def body(fields: List<&2, S.Field>) -> List<&2, Member()>:
  match fields:
    case Nil{}:
      Nil{}
    case fields:
      [("requestBody", object([("required", Json.bool(True{})),
        content(extend(schema(S.record(fields)),
          [("additionalProperties", Json.bool(False{}))]))]))]

# the inputs that are not in the body, when there are any
def given(params: List<&2, Value.Json>) -> List<&2, Member()>:
  match params:
    case Nil{}:
      Nil{}
    case params:
      [("parameters", Json.arr(params))]

# what a route may answer: a request without inputs is never refused
def answers(
  status: U32,
  answer: S.Shape,
  inputs: List<&2, I.Input>
) -> List<&2, Member()>:
  match inputs:
    case Nil{}:
      [answered(N.digits(status), "Successful Response", answer)]
    case _:
      [answered(N.digits(status), "Successful Response", answer),
        answered("422", "Validation Error", refusal())]

# all that is said of a route
def operation(doc: Doc) -> Value.Json:
  match doc:
    case Doc{_, _, id, says, +inputs, status, answer}:
      object(("operationId", Json.str(id)) <> List.concat(&2, Member(),
        [said(says), given(parameters(inputs)), body(bodies(inputs)),
          [("responses", object(answers(status, answer, inputs)))]]))

# --- the document ---

# the operations of a path
def in.path(docs: List<&2, Doc>, +path: String) -> List<&2, Member()>:
  match docs:
    case Nil{}:
      Nil{}
    case Con{Doc{+verb, +at, +id, +says, +inputs, +status, +answer}, more}:
      I.with(Member(), String.eq(at, path), (String.to_lower(verb),
        operation(Doc{verb, at, id, says, inputs, status, answer})),
        in.path(more, path))

# every path with its operations; `object` leaves out one that comes again
def paths(docs: List<&2, Doc>, +all: List<&2, Doc>) -> List<&2, Member()>:
  match docs:
    case Nil{}:
      Nil{}
    case Con{Doc{_, +path, _, _, _, _, _}, more}:
      (path, object(in.path(all, path))) <> paths(more, all)

# the named shapes in the inputs
def inputs.named(inputs: List<&2, I.Input>) -> List<&2, Member()>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{I.Input{_, S.Field{_, _, _, shape}}, more}:
      List.append(&2, Member(), named(shape), inputs.named(more))

# the named shapes in all routes
def components(docs: List<&2, Doc>) -> List<&2, Member()>:
  match docs:
    case Nil{}:
      named(refusal())
    case Con{Doc{_, _, _, _, inputs, _, answer}, more}:
      List.concat(&2, Member(), [named(answer), inputs.named(inputs),
        components(more)])

# the document of these routes
def document(
  title: String,
  version: String,
  +docs: List<&2, Doc>
) -> Value.Json:
  Json.obj([("openapi", Json.str("3.1.0")),
    ("info", Json.obj([("title", Json.str(title)),
      ("version", Json.str(version))])),
    ("paths", object(paths(docs, docs))),
    ("components", Json.obj([("schemas", object(components(docs)))]))])
