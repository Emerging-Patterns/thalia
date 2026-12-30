# What a document has to say, written as plainly as it goes.
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ../../src/shape.bend as S
import ../../src/input.bend as I
import ../../src/document.bend as D

# the first value of this name
def first_of(
  members: List<&2, D.Member()>,
  +name: String
) -> Maybe<&2, Value.Json>:
  match members:
    case Nil{}:
      None{}
    case Con{(other, value), more}:
      Bool.pick(Maybe<&2, Value.Json>, String.eq(other, name), Some{value},
        first_of(more, name))

# the names of an object's members
def names(object: Value.Json) -> List<&2, String>:
  match object:
    case Value.JObj{members}:
      names(members)
    case Value.JPair{name, _, more}:
      name <> names(more)
    case _:
      Nil{}

# --- routes ---

# whether some route has this path
def has_path(docs: List<&2, D.Doc>, +path: String) -> Bool:
  match docs:
    case Nil{}:
      False{}
    case Con{D.Doc{_, at, _, _, _, _, _}, more}:
      Bool.or(String.eq(at, path), has_path(more, path))

# what is told of the first route of this path and method, a method being
# written in small letters in a document
def first_route(
  docs: List<&2, D.Doc>,
  +path: String,
  +verb: String
) -> Maybe<&2, Value.Json>:
  match docs:
    case Nil{}:
      None{}
    case Con{D.Doc{+of, +at, id, says, inputs, status, answer}, more}:
      Bool.pick(Maybe<&2, Value.Json>,
        Bool.and(String.eq(at, path), String.eq(String.to_lower(of), verb)),
        Some{D.operation(D.Doc{of, at, id, says, inputs, status, answer})},
        first_route(more, path, verb))

# --- inputs ---

# what is told of the inputs in the path and the query
def outside(inputs: List<&2, I.Input>) -> List<&2, Value.Json>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{I.Input{I.Path{}, field}, more}:
      D.parameter(I.Path{}, field) <> outside(more)
    case Con{I.Input{I.Query{}, field}, more}:
      D.parameter(I.Query{}, field) <> outside(more)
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

# each field by its name, with its schema and what it says
def fields_of(fields: List<&2, S.Field>) -> Value.Json:
  match fields:
    case Nil{}:
      Value.JNil{}
    case Con{S.Field{name, says, presence, shape}, more}:
      Value.JPair{name,
        D.extend(D.shown(presence, D.schema(shape)), D.said(says)),
        fields_of(more)}

# the names of the fields that have to be there
def needed_of(fields: List<&2, S.Field>) -> Value.Json:
  match fields:
    case Nil{}:
      Value.JNil{}
    case Con{S.Field{name, _, S.Needed{}, _}, more}:
      Value.JCons{Json.str(name), needed_of(more)}
    case Con{S.Field{_, _, S.Optional{}, _}, more}:
      needed_of(more)
    case Con{S.Field{_, _, S.Or{_}, _}, more}:
      needed_of(more)

# the schema of an object with these fields, and more to say of it
def record_of(+fields: List<&2, S.Field>, more: Value.Json) -> Value.Json:
  Value.JObj{Value.JPair{"type", Json.str("object"),
    Value.JPair{"properties", Value.JObj{fields_of(fields)},
      Value.JPair{"required", Value.JArr{needed_of(fields)}, more}}}}

# a body with these fields and no others
def body_of(fields: List<&2, S.Field>) -> Maybe<&2, Value.Json>:
  match fields:
    case Nil{}:
      None{}
    case Con{field, more}:
      Some{D.object([("required", Json.bool(True{})),
        D.content(record_of(field <> more,
          Value.JPair{"additionalProperties", Json.bool(False{}),
            Value.JNil{}}))])}

# --- answers ---

# an answer in JSON of this schema
def answer_of(says: String, schema: Value.Json) -> Value.Json:
  Json.obj([("description", Json.str(says)),
    ("content", Json.obj([("application/json",
      Json.obj([("schema", schema)]))]))])

# the names of the shapes in a shape
def names_in(shape: S.Shape) -> List<&2, String>:
  match shape:
    case S.Many{of}:
      names_in(of)
    case S.Opt{of}:
      names_in(of)
    case S.Named{name, of}:
      name <> names_in(of)
    case S.Row{_, _, _, of, rest}:
      List.append(&2, String, names_in(of), names_in(rest))
    case _:
      Nil{}

# those of the shapes of some inputs
def names_put_in(inputs: List<&2, I.Input>) -> List<&2, String>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{I.Input{_, S.Field{_, _, _, shape}}, more}:
      List.append(&2, String, names_in(shape), names_put_in(more))

# those of the shapes of some routes, and of what is wrong with a request
def names_of(docs: List<&2, D.Doc>) -> List<&2, String>:
  match docs:
    case Nil{}:
      ["HTTPValidationError", "ValidationError"]
    case Con{D.Doc{_, _, _, _, inputs, _, answer}, more}:
      List.append(&2, String, names_in(answer),
        List.append(&2, String, names_put_in(inputs), names_of(more)))
