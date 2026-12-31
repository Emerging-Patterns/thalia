# What a document has to say, written as plainly as it goes.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/shape.bend as S
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/object.bend as Object
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/facts/defs/schemas.bend as Schemas
import ./Media.bend as Media
import ../../src/input.bend as I
import ../../src/document.bend as D
import ../../src/declared.bend as Declared
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/number.bend as N

# --- routes ---

# whether a method is one that OpenAPI has and that a route can be asked with
def is_told(+verb: String) -> Bool:
  Bool.or(String.eq(verb, "GET"), Bool.or(String.eq(verb, "PUT"),
    Bool.or(String.eq(verb, "POST"), Bool.or(String.eq(verb, "DELETE"),
      Bool.or(String.eq(verb, "OPTIONS"), Bool.or(String.eq(verb, "PATCH"),
        Bool.or(String.eq(verb, "TRACE"), False{})))))))

# the routes that have a place in a document
def placed(docs: List<&2, D.Doc>) -> List<&2, D.Doc>:
  match docs:
    case Nil{}:
      Nil{}
    case Con{D.Doc{+verb, +path, +id, +says, +inputs, +status, +answer, +refused, +sends, tag}, +more}:
      Bool.pick(List<&2, D.Doc>,
        Bool.and(String.starts_with(path, "/"), is_told(verb)),
        D.Doc{verb, path, id, says, inputs, status, answer, refused, sends, tag} <> placed(more),
        placed(more))

# a part of a path, a `{name}` being any name
def unnamed.part(+part: String) -> String:
  Bool.pick(String,
    Bool.and(String.starts_with(part, "{"), String.ends_with(part, "}")), "{}",
    part)

# the parts of a path like that
def unnamed(parts: List<&2, String>) -> List<&2, String>:
  match parts:
    case Nil{}:
      Nil{}
    case Con{part, more}:
      unnamed.part(part) <> unnamed(more)

# whether two paths differ in the names of their inputs at most
def alike(one: String, two: String) -> Bool:
  String.eq(String.join(unnamed(String.split(one, '/')), "/"),
    String.join(unnamed(String.split(two, '/')), "/"))

# the path of the first route that is alike
def first_alike(docs: List<&2, D.Doc>, +path: String) -> Maybe<&2, String>:
  match docs:
    case Nil{}:
      None{}
    case Con{D.Doc{_, +at, _, _, _, _, _, _, _, _}, more}:
      Bool.pick(Maybe<&2, String>, alike(at, path), Some{at},
        first_alike(more, path))

# whether it is this very text
def is_text(got: Maybe<&2, String>, +txt: String) -> Bool:
  match got:
    case None{}:
      False{}
    case Some{got}:
      String.eq(got, txt)

# whether a path is in the document: it is the first of those alike
def is_there(docs: List<&2, D.Doc>, +path: String) -> Bool:
  is_text(first_alike(docs, path), path)

# whether some route has this path
def has_path(docs: List<&2, D.Doc>, +path: String) -> Bool:
  match docs:
    case Nil{}:
      False{}
    case Con{D.Doc{_, at, _, _, _, _, _, _, _, _}, more}:
      Bool.or(String.eq(at, path), has_path(more, path))

# what is told of the first route of a path alike and of this method, a method
# being written in small letters in a document
def first_route(
  docs: List<&2, D.Doc>,
  +path: String,
  +verb: String
) -> Maybe<&2, Value.Json>:
  match docs:
    case Nil{}:
      None{}
    case Con{D.Doc{+of, +at, id, says, inputs, status, answer, refused, sends, tag}, more}:
      Bool.pick(Maybe<&2, Value.Json>,
        Bool.and(alike(at, path), String.eq(String.to_lower(of), verb)),
        Some{D.operation(D.under(path,
          D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}))},
        first_route(more, path, verb))

# --- inputs ---

# what is told of the inputs in the path, the query, the headers and the cookies
def outside(inputs: List<&2, I.Input>) -> List<&2, Value.Json>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{I.Input{I.Path{}, field}, more}:
      D.parameter(I.Path{}, field) <> outside(more)
    case Con{I.Input{I.Query{}, field}, more}:
      D.parameter(I.Query{}, field) <> outside(more)
    case Con{I.Input{I.Header{}, field}, more}:
      D.parameter(I.Header{}, field) <> outside(more)
    case Con{I.Input{I.Cookie{}, field}, more}:
      D.parameter(I.Cookie{}, field) <> outside(more)
    case Con{I.Input{I.Body{}, _}, more}:
      outside(more)

# the inputs in the body
def inside(inputs: List<&2, I.Input>) -> List<&2, S.Field>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{I.Input{I.Path{}, _}, more}:
      inside(more)
    case Con{I.Input{I.Query{}, _}, more}:
      inside(more)
    case Con{I.Input{I.Header{}, _}, more}:
      inside(more)
    case Con{I.Input{I.Cookie{}, _}, more}:
      inside(more)
    case Con{I.Input{I.Body{}, field}, more}:
      field <> inside(more)

# an array, unless it would be empty
def unless_empty(values: List<&2, Value.Json>) -> Maybe<&2, Value.Json>:
  match values:
    case Nil{}:
      None{}
    case Con{value, more}:
      Some{Json.arr(value <> more)}

# --- records ---

# a body with these fields and no others
def body_of(fields: List<&2, S.Field>) -> Maybe<&2, Value.Json>:
  match fields:
    case Nil{}:
      None{}
    case Con{field, more}:
      Some{Object.object([("required", Json.bool(True{})),
        D.content(Schemas.record_of(D.shapes(), field <> more,
          Value.JPair{"additionalProperties", Json.bool(False{}),
            Value.JNil{}}))])}

# --- answers ---

# an answer in JSON of this schema
def answer_of(says: String, schema: Value.Json) -> Value.Json:
  Json.obj([("description", Json.str(says)),
    ("content", Json.obj([("application/json",
      Json.obj([("schema", schema)]))]))])

# the answers to some declared refusals: each its status, what is said of it,
# and a reference to the shape of a refusal
def refusals(
  refused: List<&2, Declared.Refusal()>
) -> List<&2, Object.Member()>:
  match refused:
    case Nil{}:
      Nil{}
    case Con{(status, says), more}:
      (N.digits(status), answer_of(says,
        Json.obj([("$ref", Json.str("#/components/schemas/HTTPRefusal"))])))
        <> refusals(more)

# the name of that shape, when a route has a refusal: one it declares, or the
# 415 that a route with a body has
def refusal_name(
  refused: List<&2, Declared.Refusal()>,
  takes: Bool
) -> List<&2, String>:
  match refused takes:
    case Nil{} False{}:
      Nil{}
    case _ _:
      ["HTTPRefusal"]

# those of the shapes of some inputs
def names_put_in(inputs: List<&2, I.Input>) -> List<&2, String>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{I.Input{_, S.Field{_, _, _, shape}}, more}:
      List.append(&2, String, Schemas.names_in(shape), names_put_in(more))

# those of the shapes of some routes, and of what is wrong with a request
def names_of(docs: List<&2, D.Doc>) -> List<&2, String>:
  match docs:
    case Nil{}:
      ["HTTPValidationError", "ValidationError"]
    case Con{D.Doc{_, _, _, _, +inputs, _, answer, refused, sends, _}, more}:
      List.append(&2, String, Schemas.names_in(answer),
        List.append(&2, String, names_put_in(inputs),
          List.append(&2, String, refusal_name(refused, Media.takes_body(inputs)),
            names_of(more))))
