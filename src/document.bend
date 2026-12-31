# The OpenAPI 3.1 document of a list of routes.
import Base
import ezhttp@0.54.0.0/src/http.bend as Http
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc5e55043351cdf0f8efa120da1a9b207/src/number.bend as N
import 0xc5e55043351cdf0f8efa120da1a9b207/src/shape.bend as S
import 0xc5e55043351cdf0f8efa120da1a9b207/src/object.bend as Object
import 0xc5e55043351cdf0f8efa120da1a9b207/src/json_schema.bend as J
import 0xc5e55043351cdf0f8efa120da1a9b207/src/declared.bend as Shapes
import ./input.bend as I
import ./declared.bend as Declared

# a route as it is told of
type Doc is Data:
  Doc{verb: String, path: String, id: String, says: String,
    inputs: List<&2, I.Input>, status: U32, answer: S.Shape,
    refused: List<&2, Declared.Refusal()>, sends: List<&2, Declared.Sent()>}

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

# why a route refused, in the answer to it
def refused.shape() -> S.Shape:
  S.Named{"HTTPRefusal",
    S.record([S.Field{"detail", "", S.Needed{}, S.Str{}}])}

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
    case S.Field{name, says, +presence, +shape}:
      Object.extend(Json.obj([("name", Json.str(name)),
        ("in", Json.str(I.place.name(place))),
        ("required", Json.bool(J.is_needed(presence))),
        ("schema", J.shown(S.sent(presence, shape),
          J.json_schema(shapes(), shape)))]),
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

# the answer of a route's own status, with no content when HTTP gives that
# status no body
def succeeded(
  bare: Bool,
  +status: String,
  answer: S.Shape
) -> Object.Member():
  match bare:
    case True{}:
      (status, Object.object([("description",
        Json.str("Successful Response"))]))
    case False{}:
      answered(status, "Successful Response", answer)

# the answer of a route whose own status is that of a refused request: one of
# the two, its own first
def either(+status: String, answer: S.Shape) -> Object.Member():
  (status, Object.object([
    ("description", Json.str("Successful Response or Validation Error")),
    content(Json.obj([("anyOf", Json.arr([J.json_schema(shapes(), answer),
      J.json_schema(shapes(), refusal())]))]))]))

# what a route with inputs may answer: its own answer and, its request refused,
# a 422. One status is told of once
def refusable(
  own: Bool,
  +status: U32,
  answer: S.Shape
) -> List<&2, Object.Member()>:
  match own:
    case True{}:
      [either(N.digits(status), answer)]
    case False{}:
      [succeeded(Declared.bodiless(status), N.digits(status), answer),
        answered("422", "Validation Error", refusal())]

# what a route may answer: a request without inputs is never refused
def answers(
  +status: U32,
  answer: S.Shape,
  inputs: List<&2, I.Input>
) -> List<&2, Object.Member()>:
  match inputs:
    case Nil{}:
      [succeeded(Declared.bodiless(status), N.digits(status), answer)]
    case _:
      refusable(U32.is_eq(status, 422), status, answer)

# the 415 that a route with a body answers when the request says it is no JSON
def unlabelled() -> Object.Member():
  answered("415", "Unsupported Media Type", refused.shape())

# the answer of a route whose own status is that one: one of the two
def either.labelled(answer: S.Shape) -> Object.Member():
  ("415", Object.object([
    ("description", Json.str("Successful Response or Unsupported Media Type")),
    content(Json.obj([("anyOf", Json.arr([J.json_schema(shapes(), answer),
      J.json_schema(shapes(), refused.shape())]))]))]))

# a route's own answer replaced by the one of two, when it is first
def relabelled(
  answer: S.Shape,
  answers: List<&2, Object.Member()>
) -> List<&2, Object.Member()>:
  match answers:
    case Nil{}:
      Nil{}
    case Con{_, more}:
      either.labelled(answer) <> more

# what a route may answer with that 415: none without a body, none of its own
# when the route declares a 415, which then stands for both
def labelled(
  takes: Bool,
  told: Bool,
  own: Bool,
  answer: S.Shape,
  answers: List<&2, Object.Member()>
) -> List<&2, Object.Member()>:
  match takes told own:
    case False{} _ _:
      answers
    case True{} True{} _:
      answers
    case True{} False{} True{}:
      relabelled(answer, answers)
    case True{} False{} False{}:
      List.append(&2, Object.Member(), answers, [unlabelled()])

# what a route answers of itself, beside the refusals it declares
def own(
  +status: U32,
  +answer: S.Shape,
  +inputs: List<&2, I.Input>,
  refused: List<&2, Declared.Refusal()>
) -> List<&2, Object.Member()>:
  labelled(I.body.any(inputs), Declared.among(415, Declared.codes(refused)),
    U32.is_eq(status, 415), answer, answers(status, answer, inputs))

# the answers to the refusals a route says it has
def declared(
  refused: List<&2, Declared.Refusal()>
) -> List<&2, Object.Member()>:
  match refused:
    case Nil{}:
      Nil{}
    case Con{(status, says), more}:
      answered(N.digits(status), says, refused.shape()) <> declared(more)

# the shape of a refusal by name, when a route has one: of its own, or the 415
# of a route with a body
def refused.named(
  refused: List<&2, Declared.Refusal()>,
  takes: Bool
) -> List<&2, Object.Member()>:
  match refused takes:
    case Nil{} False{}:
      Nil{}
    case _ _:
      J.named(shapes(), refused.shape())

# a member, when it holds, before the rest
def kept(
  holds: Bool,
  member: Object.Member(),
  rest: List<&2, Object.Member()>
) -> List<&2, Object.Member()>:
  match holds:
    case True{}:
      member <> rest
    case False{}:
      rest

# the headers declared under this status, each a text
def fields(
  sends: List<&2, Declared.Sent()>,
  +code: String
) -> List<&2, Object.Member()>:
  match sends:
    case Nil{}:
      Nil{}
    case Con{(status, (name, says)), more}:
      kept(String.eq(N.digits(status), code),
        (name, Json.obj([("description", Json.str(says)),
          ("schema", Json.obj([("type", Json.str("string"))]))])),
        fields(more, code))

# an answer with the headers declared under its status, when there are any
def noting(
  named: List<&2, Object.Member()>,
  answer: Value.Json
) -> Value.Json:
  match named:
    case Nil{}:
      answer
    case named:
      Object.extend(answer, [("headers", Object.object(named))])

# each of these answers with its headers
def noted.each(
  answers: List<&2, Object.Member()>,
  +sends: List<&2, Declared.Sent()>
) -> List<&2, Object.Member()>:
  match answers:
    case Nil{}:
      Nil{}
    case Con{(+code, answer), more}:
      (code, noting(fields(sends, code), answer)) <> noted.each(more, sends)

# an answer for each status a header is declared under. The document takes
# those whose status has no other answer
def unanswered(
  sends: List<&2, Declared.Sent()>,
  +all: List<&2, Declared.Sent()>
) -> List<&2, Object.Member()>:
  match sends:
    case Nil{}:
      Nil{}
    case Con{(+status, _), more}:
      (N.digits(status), noting(fields(all, N.digits(status)),
        Object.object([("description", Json.str(Http.reason(status)))])))
        <> unanswered(more, all)

# a route's answers, with what it declares of their headers
def noted(
  +sends: List<&2, Declared.Sent()>,
  answers: List<&2, Object.Member()>
) -> List<&2, Object.Member()>:
  match sends:
    case Nil{}:
      answers
    case Con{+first, +more}:
      List.append(&2, Object.Member(), noted.each(answers, first <> more),
        unanswered(first <> more, first <> more))

# the name of a route for programs, unless it has none
def identified(+id: String) -> List<&2, Object.Member()>:
  J.when(Bool.not(String.is_empty(id)), [("operationId", Json.str(id))])

# all that is said of a route
def operation(doc: Doc) -> Value.Json:
  match doc:
    case Doc{_, _, id, says, +inputs, status, answer, +refused, +sends}:
      Object.object(List.concat(&2,
        Object.Member(), [identified(id), J.said(says),
          given(parameters(inputs)),
          body(bodies(inputs)), [("responses", Object.object(noted(sends,
          List.append(&2, Object.Member(),
            own(status, answer, inputs, refused), declared(refused)))))]]))

# --- paths ---

# a part of a path without the name of its input
def bare.part(+part: String) -> String:
  Bool.pick(String, Declared.is_slot(part), "{}", part)

# the parts of a path without the names of its inputs
def bare(parts: List<&2, String>) -> List<&2, String>:
  match parts:
    case Nil{}:
      Nil{}
    case Con{part, more}:
      bare.part(part) <> bare(more)

# a path without the names of its inputs
def unnamed(path: String) -> String:
  String.join(bare(String.split(path, '/')), "/")

# whether two paths differ in the names of their inputs at most: to OpenAPI
# they are one
def alike(one: String, two: String) -> Bool:
  String.eq(unnamed(one), unnamed(two))

# this, when it holds, else what comes after, which is not gone through
# otherwise
def or_else(-A: Data, holds: Bool, this: A, rest: Unit -> A) -> A:
  match holds:
    case True{}:
      this
    case False{}:
      rest(Unit{})

# the path of the first route that is alike
def first_alike(docs: List<&2, Doc>, +path: String) -> Maybe<&2, String>:
  match docs:
    case Nil{}:
      None{}
    case Con{Doc{_, +at, _, _, _, _, _, _, _}, more}:
      or_else(Maybe<&2, String>, alike(at, path), Some{at},
        _u => first_alike(more, path))

# the path under which a route of this one is told of
def told_as(all: List<&2, Doc>, +path: String) -> String:
  Maybe.default(&2, String, first_alike(all, path), path)

# the name that is where this one is in the other names
def renamed(
  from: List<&2, String>,
  to: List<&2, String>,
  +name: String
) -> String:
  match from to:
    case Con{one, from} Con{other, to}:
      or_else(String, String.eq(one, name), other,
        _u => renamed(from, to, name))
    case _ _:
      name

# the name of an input in this place, after the renaming: only one in the path
# has another
def named_in(
  place: I.Place,
  from: List<&2, String>,
  to: List<&2, String>,
  name: String
) -> String:
  match place:
    case I.Path{}:
      renamed(from, to, name)
    case _:
      name

# these inputs, those in the path renamed
def renaming(
  +from: List<&2, String>,
  +to: List<&2, String>,
  inputs: List<&2, I.Input>
) -> List<&2, I.Input>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{I.Input{+place, S.Field{+name, says, presence, shape}}, more}:
      I.Input{place,
        S.Field{named_in(place, from, to, name), says, presence, shape}}
        <> renaming(from, to, more)

# a route as it is told of under a path that is alike: its path inputs have the
# names that are in that path
def under(path: String, doc: Doc) -> Doc:
  match doc:
    case Doc{verb, +at, id, says, inputs, status, answer, refused, sends}:
      Doc{verb, at, id, says,
        renaming(Declared.slots(String.split(at, '/')),
          Declared.slots(String.split(path, '/')), inputs), status, answer, refused, sends}

# --- the document ---

# the operations of a path
def in.path(docs: List<&2, Doc>, +path: String) -> List<&2, Object.Member()>:
  match docs:
    case Nil{}:
      Nil{}
    case Con{Doc{+verb, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, more}:
      I.with(Object.Member(), alike(at, path), (String.to_lower(verb),
        operation(under(path, Doc{verb, at, id, says, inputs, status, answer, refused, sends}))),
        in.path(more, path))

# every path with its operations: paths that are alike are one, the first of
# them; `object` leaves out one that comes again
def paths(docs: List<&2, Doc>, +all: List<&2, Doc>) -> List<&2, Object.Member()>:
  match docs:
    case Nil{}:
      Nil{}
    case Con{Doc{_, path, _, _, _, _, _, _, _}, more}:
      +key = told_as(all, path)
      (key, Object.object(in.path(all, key))) <> paths(more, all)

# --- the same, without reading every path for every other ---

# a route and its path without the names of its inputs, which is worked out
# once
def Keyed() -> Data:
  Sigma<&2, &2, String, _ => Doc>

# each route with it
def keyed(docs: List<&2, Doc>) -> List<&2, Keyed()>:
  match docs:
    case Nil{}:
      Nil{}
    case Con{Doc{verb, +path, id, says, inputs, status, answer, refused, sends}, more}:
      (unnamed(path), Doc{verb, path, id, says, inputs, status, answer, refused, sends})
        <> keyed(more)

# `first_alike`, of the path that is this one without names
def keyed.first(routes: List<&2, Keyed()>, +bare: String) -> Maybe<&2, String>:
  match routes:
    case Nil{}:
      None{}
    case Con{(was, Doc{_, at, _, _, _, _, _, _, _}), more}:
      or_else(Maybe<&2, String>, String.eq(was, bare), Some{at},
        _u => keyed.first(more, bare))

# a route's operation before others, when it is told of under this path. It is
# made only then
def keyed.one(
  hit: Bool,
  path: String,
  doc: Doc,
  rest: List<&2, Object.Member()>
) -> List<&2, Object.Member()>:
  match hit doc:
    case True{} Doc{+verb, at, id, says, inputs, status, answer, refused, sends}:
      (String.to_lower(verb), operation(under(path,
        Doc{verb, at, id, says, inputs, status, answer, refused, sends}))) <> rest
    case False{} _:
      rest

# `in.path`, of the path that is this one without names
def keyed.in(
  routes: List<&2, Keyed()>,
  +bare: String,
  +path: String
) -> List<&2, Object.Member()>:
  match routes:
    case Nil{}:
      Nil{}
    case Con{(was, doc), more}:
      keyed.one(String.eq(was, bare), path, doc, keyed.in(more, bare, path))

# `paths`, of these routes among all of them
def keyed.paths(
  routes: List<&2, Keyed()>,
  +all: List<&2, Keyed()>
) -> List<&2, Object.Member()>:
  match routes:
    case Nil{}:
      Nil{}
    case Con{(was, Doc{_, path, _, _, _, _, _, _, _}), more}:
      +key = Maybe.default(&2, String, keyed.first(all, was), path)
      (key, Object.object(keyed.in(all, unnamed(key), key)))
        <> keyed.paths(more, all)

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
    case Con{Doc{_, _, _, _, +inputs, _, answer, refused, sends}, more}:
      List.concat(&2, Object.Member(), [J.named(shapes(), answer),
        inputs.named(inputs), refused.named(refused, I.body.any(inputs)),
        components(more)])

# --- what is told of ---

# the methods OpenAPI has a place for that a route can be asked with. A HEAD is
# answered as GET, so a route of HEAD is never asked
def methods() -> List<&2, String>:
  ["GET", "PUT", "POST", "DELETE", "OPTIONS", "PATCH", "TRACE"]

# whether OpenAPI has a place for a route: its path is written from the root, as
# the `*` of `OPTIONS *` is not, and its method is one of those
def placed(doc: Doc) -> Bool:
  match doc:
    case Doc{verb, path, _, _, _, _, _, _, _}:
      Bool.and(String.starts_with(path, "/"), Shapes.has(verb, methods()))

# the routes that are told of
def listed(docs: List<&2, Doc>) -> List<&2, Doc>:
  match docs:
    case Nil{}:
      Nil{}
    case Con{+doc, more}:
      I.with(Doc, placed(doc), doc, listed(more))

# these routes, a name for programs left to the first that has it: in a
# document no two have one
def once_ids(docs: List<&2, Doc>, seen: List<&2, String>) -> List<&2, Doc>:
  match docs:
    case Nil{}:
      Nil{}
    case Con{Doc{verb, path, +id, says, inputs, status, answer, refused, sends}, more}:
      +had = seen
      Doc{verb, path, Bool.pick(String, Shapes.has(id, had), "", id), says,
        inputs, status, answer, refused, sends} <> once_ids(more, id <> had)

# the document of these routes
def document(
  title: String,
  version: String,
  +docs: List<&2, Doc>
) -> Value.Json:
  +told = keyed(once_ids(listed(docs), Nil{}))
  Json.obj([("openapi", Json.str("3.1.0")),
    ("info", Json.obj([("title", Json.str(title)),
      ("version", Json.str(version))])),
    ("paths", Object.object(keyed.paths(told, told))),
    ("components", Json.obj([("schemas", Object.object(components(docs)))]))])
