# What the document says of a route's answers is what it answers: its own status
# with its answer's schema, or with no content when it is 204, 205 or 304, which
# are sent with no body (RepliesFitTheirStatus), and, when it has inputs, 422
# with the errors'. With a body input it has 415 too, for a body that isn't
# labelled as JSON, unless the route declares a 415 of its own, which then
# stands for both. An operation has each status once: when the route's own is
# 422 and it has inputs, the one answer under it is either of the two, its own
# first. Every
# shape by name that a route has, in an input or an answer, however deep, is
# under `components`, so that no `$ref` leads nowhere.
#
# Two different shapes of one name are not told apart: the document has the
# first. A refusal of a handler's own, such as its 404, is in the document only
# when the route declares it (RefusalsAreTold).
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/facts/defs/objects.bend as Members
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/number.bend as N
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/shape.bend as S
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/check.bend as Check
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/object.bend as Object
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/json_schema.bend as J
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/declared.bend as Shapes
import ./defs/Documents.bend as Defs
import ./defs/Media.bend as Media
import ./defs/Statuses.bend as Statuses
import ../src/input.bend as I
import ../src/document.bend as D
import ../src/declared.bend as Declared

# LAW: a route has its own answers, and after them those of the refusals it
# declares
law responses_told:
  for +verb: String
  for +path: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for +refused: List<&2, Declared.Refusal()>
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  {Check.member(D.operation(D.Doc{verb, path, id, says, inputs, status,
    answer, refused, sends, tag}), "responses")
    == Some{Object.object(D.noted(sends, List.append(&2, Object.Member(),
      D.own(status, answer, inputs, refused),
      Defs.refusals(refused))))}
    : Maybe<&2, Value.Json>}

# LAW: a route without a body input has no 415 of thalia's
law no_415_told:
  for +status: U32
  for +answer: S.Shape
  for +inputs: List<&2, I.Input>
  for +refused: List<&2, Declared.Refusal()>
  for +none: {Media.takes_body(inputs) == False{} : Bool}
  {D.own(status, answer, inputs, refused) == D.answers(status, answer, inputs)
    : List<&2, Object.Member()>}

# LAW: one with a body input has, after what else it answers, the 415 of a body
# that isn't labelled as JSON (OnlyJsonBodiesAreRead)
law media_told:
  for +status: U32
  for +answer: S.Shape
  for +inputs: List<&2, I.Input>
  for +refused: List<&2, Declared.Refusal()>
  for +takes: {Media.takes_body(inputs) == True{} : Bool}
  for +free: {Declared.among(415, Declared.codes(refused)) == False{} : Bool}
  for +other: {U32.is_eq(status, 415) == False{} : Bool}
  {D.own(status, answer, inputs, refused) == List.append(&2, Object.Member(),
    D.answers(status, answer, inputs), [("415", Defs.answer_of(
      "Unsupported Media Type", Json.obj([("$ref",
        Json.str("#/components/schemas/HTTPRefusal"))])))])
    : List<&2, Object.Member()>}

# LAW: a 415 that the route declares stands for thalia's too, so the status is
# told of once
law declared_media:
  for +status: U32
  for +answer: S.Shape
  for +inputs: List<&2, I.Input>
  for +refused: List<&2, Declared.Refusal()>
  for +told: {Declared.among(415, Declared.codes(refused)) == True{} : Bool}
  {D.own(status, answer, inputs, refused) == D.answers(status, answer, inputs)
    : List<&2, Object.Member()>}

# LAW: an own status of 415 is told of together with it, as one of the two
law own_media:
  for +answer: S.Shape
  for +inputs: List<&2, I.Input>
  for +refused: List<&2, Declared.Refusal()>
  for +takes: {Media.takes_body(inputs) == True{} : Bool}
  for +free: {Declared.among(415, Declared.codes(refused)) == False{} : Bool}
  {Check.member(Object.object(D.own(415, answer, inputs, refused)), "415")
    == Some{Defs.answer_of("Successful Response or Unsupported Media Type",
      Json.obj([("anyOf", Json.arr([J.json_schema(D.shapes(), answer),
        Json.obj([("$ref",
          Json.str("#/components/schemas/HTTPRefusal"))])]))]))}
    : Maybe<&2, Value.Json>}

# LAW: without inputs that is the one of its status
law status_told:
  for +status: U32
  for +answer: S.Shape
  for +has: {Statuses.is_bodiless(status) == False{} : Bool}
  {D.answers(status, answer, Nil{}) == [(N.digits(status),
    Defs.answer_of("Successful Response", J.json_schema(D.shapes(), answer)))]
    : List<&2, Object.Member()>}

# LAW: with inputs, 422 too, beside an own status that is another
law refusal_told:
  for +status: U32
  for +answer: S.Shape
  for +input: I.Input
  for +more: List<&2, I.Input>
  for +has: {Statuses.is_bodiless(status) == False{} : Bool}
  for +other: {U32.is_eq(status, 422) == False{} : Bool}
  {D.answers(status, answer, input <> more) == [(N.digits(status),
      Defs.answer_of("Successful Response", J.json_schema(D.shapes(), answer))),
    ("422", Defs.answer_of("Validation Error", Json.obj([("$ref",
      Json.str("#/components/schemas/HTTPValidationError"))])))]
    : List<&2, Object.Member()>}

# LAW: an own status of 422 is told of together with it, as one of the two
law both_told:
  for +status: U32
  for +answer: S.Shape
  for +input: I.Input
  for +more: List<&2, I.Input>
  for +same: {U32.is_eq(status, 422) == True{} : Bool}
  {D.answers(status, answer, input <> more) == [(N.digits(status),
    Defs.answer_of("Successful Response or Validation Error", Json.obj([
      ("anyOf", Json.arr([J.json_schema(D.shapes(), answer), Json.obj([("$ref",
        Json.str("#/components/schemas/HTTPValidationError"))])]))])))]
    : List<&2, Object.Member()>}

# LAW: no route has a status twice among its answers, so none of them is left
# out of its operation
law statuses_once:
  for +status: U32
  for +answer: S.Shape
  for +inputs: List<&2, I.Input>
  {Shapes.distinct(Members.keys(D.answers(status, answer, inputs))) == True{}
    : Bool}

# LAW: a status without a body has no content, without inputs or with them
law bodiless_told:
  for +status: U32
  for +answer: S.Shape
  for +input: I.Input
  for +more: List<&2, I.Input>
  for +none: {Statuses.is_bodiless(status) == True{} : Bool}
  ({D.answers(status, answer, Nil{}) == [(N.digits(status),
      Json.obj([("description", Json.str("Successful Response"))]))]
      : List<&2, Object.Member()>}
    & {D.answers(status, answer, input <> more) == [(N.digits(status),
        Json.obj([("description", Json.str("Successful Response"))])),
      ("422", Defs.answer_of("Validation Error", Json.obj([("$ref",
        Json.str("#/components/schemas/HTTPValidationError"))])))]
      : List<&2, Object.Member()>})

# LAW: the document's components are the shapes by name
law components_there:
  for title: String
  for version: String
  for +docs: List<&2, D.Doc>
  {Check.member(D.document(title, version, docs), "components")
    == Some{Json.obj([("schemas", Object.object(D.components(docs)))])}
    : Maybe<&2, Value.Json>}

# LAW: each that a route has is there
law names_there:
  for +docs: List<&2, D.Doc>
  for +name: String
  for +has: {Shapes.has(name, Defs.names_of(docs)) == True{} : Bool}
  {Maybe.is_some(&2, Value.Json,
    Check.member(Object.object(D.components(docs)), name)) == True{} : Bool}

# LAW: which is where a shape by name says it is
law named_told:
  for +name: String
  for +of: S.Shape
  {J.json_schema(D.shapes(), S.Named{name, of}) == Json.obj([("$ref",
    Json.str("#/components/schemas/" ++ name))]) : Value.Json}
