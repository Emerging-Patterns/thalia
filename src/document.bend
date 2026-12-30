# The OpenAPI 3.1 document of a list of routes.
import Base
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value
import 0xa3bd90e7b67e3adaedd3d8710b548541/src/number.bend as N
import 0xa3bd90e7b67e3adaedd3d8710b548541/src/shape.bend as S
import 0xa3bd90e7b67e3adaedd3d8710b548541/src/object.bend as Object
import 0xa3bd90e7b67e3adaedd3d8710b548541/src/json_schema.bend as J
import 0xa3bd90e7b67e3adaedd3d8710b548541/src/declared.bend as Shapes
import ./input.bend as I

# a route as it is told of
type Doc is Data:
  Doc{verb: String, path: String, id: String, says: String,
    inputs: List<&2, I.Input>, status: U32, answer: S.Shape}

# where the shapes by name are
def shapes() -> String:
  "#/components/schemas/"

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
def content(schema: Value.Json) -> Object.Member():
  ("content",
    Json.obj([("application/json", Json.obj([("schema", schema)]))]))

# an answer: its status, what it is and its shape
def answered(status: String, says: String, shape: S.Shape) -> Object.Member():
  (status, Object.object([("description", Json.str(says)),
    content(J.json_schema(shapes(), shape))]))

# an input that is not in the body
def parameter(place: I.Place, field: S.Field) -> Value.Json:
  match field:
    case S.Field{name, says, +presence, shape}:
      Object.extend(Json.obj([("name", Json.str(name)),
        ("in", Json.str(I.place.name(place))),
        ("required", Json.bool(J.is_needed(presence))),
        ("schema", J.shown(presence, J.json_schema(shapes(), shape)))]),
        J.said(says))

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
def body(fields: List<&2, S.Field>) -> List<&2, Object.Member()>:
  match fields:
    case Nil{}:
      Nil{}
    case fields:
      [("requestBody", Object.object([("required", Json.bool(True{})),
        content(Object.extend(J.json_schema(shapes(), S.record(fields)),
          [("additionalProperties", Json.bool(False{}))]))]))]

# the inputs that are not in the body, when there are any
def given(params: List<&2, Value.Json>) -> List<&2, Object.Member()>:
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
) -> List<&2, Object.Member()>:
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
      Object.object(("operationId", Json.str(id)) <> List.concat(&2,
        Object.Member(), [J.said(says), given(parameters(inputs)),
          body(bodies(inputs)), [("responses", Object.object(answers(status, answer, inputs)))]]))

# --- the document ---

# the operations of a path
def in.path(docs: List<&2, Doc>, +path: String) -> List<&2, Object.Member()>:
  match docs:
    case Nil{}:
      Nil{}
    case Con{Doc{+verb, +at, +id, +says, +inputs, +status, +answer}, more}:
      I.with(Object.Member(), String.eq(at, path), (String.to_lower(verb),
        operation(Doc{verb, at, id, says, inputs, status, answer})),
        in.path(more, path))

# every path with its operations; `object` leaves out one that comes again
def paths(docs: List<&2, Doc>, +all: List<&2, Doc>) -> List<&2, Object.Member()>:
  match docs:
    case Nil{}:
      Nil{}
    case Con{Doc{_, +path, _, _, _, _, _}, more}:
      (path, Object.object(in.path(all, path))) <> paths(more, all)

# the named shapes in the inputs
def inputs.named(inputs: List<&2, I.Input>) -> List<&2, Object.Member()>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{I.Input{_, S.Field{_, _, _, shape}}, more}:
      List.append(&2, Object.Member(), J.named(shapes(), shape),
        inputs.named(more))

# the named shapes in all routes
def components(docs: List<&2, Doc>) -> List<&2, Object.Member()>:
  match docs:
    case Nil{}:
      J.named(shapes(), refusal())
    case Con{Doc{_, _, _, _, inputs, _, answer}, more}:
      List.concat(&2, Object.Member(), [J.named(shapes(), answer),
        inputs.named(inputs), components(more)])

# --- what is told of ---

# the methods OpenAPI has a place for that a route can be asked with. A HEAD is
# answered as GET, so a route of HEAD is never asked
def methods() -> List<&2, String>:
  ["GET", "PUT", "POST", "DELETE", "OPTIONS", "PATCH", "TRACE"]

# whether OpenAPI has a place for a route: its path is written from the root, as
# the `*` of `OPTIONS *` is not, and its method is one of those
def placed(doc: Doc) -> Bool:
  match doc:
    case Doc{verb, path, _, _, _, _, _}:
      Bool.and(String.starts_with(path, "/"), Shapes.has(verb, methods()))

# the routes that are told of
def listed(docs: List<&2, Doc>) -> List<&2, Doc>:
  match docs:
    case Nil{}:
      Nil{}
    case Con{+doc, more}:
      I.with(Doc, placed(doc), doc, listed(more))

# the document of these routes
def document(
  title: String,
  version: String,
  +docs: List<&2, Doc>
) -> Value.Json:
  +told = listed(docs)
  Json.obj([("openapi", Json.str("3.1.0")),
    ("info", Json.obj([("title", Json.str(title)),
      ("version", Json.str(version))])),
    ("paths", Object.object(paths(told, told))),
    ("components", Json.obj([("schemas", Object.object(components(docs)))]))])
