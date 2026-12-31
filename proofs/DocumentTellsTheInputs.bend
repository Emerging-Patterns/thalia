# proofs of laws/DocumentTellsTheInputs.bend
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/shape.bend as S
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/cells.bend as Cells
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/objects.bend as Objects
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/object.bend as Object
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/json_schema.bend as J
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/defs/objects.bend as Members
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/defs/schemas.bend as Schemas
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/schemas.bend as SchemaFacts
import ../laws/DocumentTellsTheInputs.bend as Laws
import ../laws/defs/Documents.bend as Defs
import ../src/input.bend as I
import ../src/document.bend as D
import ./lemmas/Operations.bend as Operations

# --- which inputs ---

# the parameters are those outside the body
law outside_same:
  for +inputs: List<&2, I.Input>
  {D.parameters(inputs) == Defs.outside(inputs) : List<&2, Value.Json>}

def outside_same(inputs):
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{I.Path{}, +field}, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>,
        xx => D.parameter(I.Path{}, field) <> xx, D.parameters(more),
        Defs.outside(more), outside_same(more))
    case Con{I.Input{I.Query{}, +field}, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>,
        xx => D.parameter(I.Query{}, field) <> xx, D.parameters(more),
        Defs.outside(more), outside_same(more))
    case Con{I.Input{I.Header{}, +field}, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>,
        xx => D.parameter(I.Header{}, field) <> xx, D.parameters(more),
        Defs.outside(more), outside_same(more))
    case Con{I.Input{I.Cookie{}, +field}, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>,
        xx => D.parameter(I.Cookie{}, field) <> xx, D.parameters(more),
        Defs.outside(more), outside_same(more))
    case Con{I.Input{I.Body{}, _}, +more}:
      outside_same(more)

# those of the body are the others
law inside_same:
  for +inputs: List<&2, I.Input>
  {D.bodies(inputs) == Defs.inside(inputs) : List<&2, S.Field>}

def inside_same(inputs):
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{I.Path{}, _}, +more}:
      inside_same(more)
    case Con{I.Input{I.Query{}, _}, +more}:
      inside_same(more)
    case Con{I.Input{I.Header{}, _}, +more}:
      inside_same(more)
    case Con{I.Input{I.Cookie{}, _}, +more}:
      inside_same(more)
    case Con{I.Input{I.Body{}, +field}, +more}:
      Equal.cong(List<&2, S.Field>, List<&2, S.Field>, xx => field <> xx,
        D.bodies(more), Defs.inside(more), inside_same(more))

# --- operations ---

# what the first body there is says
def said_body(members: List<&2, Object.Member()>) -> Maybe<&2, Value.Json>:
  Members.first_of(members, "requestBody")

# the body, in the words of its fields
law body_same:
  for +fields: List<&2, S.Field>
  {said_body(D.body(fields)) == Defs.body_of(fields) : Maybe<&2, Value.Json>}

def body_same(fields):
  match fields:
    case Nil{}:
      {==}
    case Con{+field, +more}:
      %Equal.sym(Value.Json, J.json_schema(D.shapes(), S.record(field <> more)),
        Schemas.record_of(D.shapes(), field <> more, Value.JNil{}),
        SchemaFacts.record_told(D.shapes(), field <> more)) :
        {Some{Object.object([("required", Json.bool(True{})), D.content(Object.extend(_,
          [("additionalProperties", Json.bool(False{}))]))])}
          == Defs.body_of(field <> more) : Maybe<&2, Value.Json>}
      {==}

# its parameters
law first_parameters:
  for +has: Bool
  for +says: String
  for +params: List<&2, Value.Json>
  for +fields: List<&2, S.Field>
  for +responses: Value.Json
  {Members.first_of(Operations.members(has, says, params, fields, responses),
    "parameters") == Defs.unless_empty(params) : Maybe<&2, Value.Json>}

def first_parameters(has, says, params, fields, responses):
  match has params fields:
    case True{} Nil{} Nil{}:
      {==}
    case True{} Nil{} Con{_, _}:
      {==}
    case True{} Con{_, _} _:
      {==}
    case False{} Nil{} Nil{}:
      {==}
    case False{} Nil{} Con{_, _}:
      {==}
    case False{} Con{_, _} _:
      {==}

# its body
law first_body:
  for +has: Bool
  for +says: String
  for +params: List<&2, Value.Json>
  for +fields: List<&2, S.Field>
  for +responses: Value.Json
  {Members.first_of(Operations.members(has, says, params, fields, responses),
    "requestBody") == said_body(D.body(fields)) : Maybe<&2, Value.Json>}

def first_body(has, says, params, fields, responses):
  match has params fields:
    case True{} Nil{} Nil{}:
      {==}
    case True{} Nil{} Con{_, _}:
      {==}
    case True{} Con{_, _} Nil{}:
      {==}
    case True{} Con{_, _} Con{_, _}:
      {==}
    case False{} Nil{} Nil{}:
      {==}
    case False{} Nil{} Con{_, _}:
      {==}
    case False{} Con{_, _} Nil{}:
      {==}
    case False{} Con{_, _} Con{_, _}:
      {==}

def Laws.parameters_told(verb, path, id, says, inputs, status, answer, refused, sends, tag):
  +has = Bool.not(String.is_empty(says))
  +responses = Object.object(D.noted(sends, List.append(&2, Object.Member(),
    D.own(status, answer, inputs, refused), D.declared(refused))))
  +named = Bool.not(String.is_empty(id))
  +rest = Operations.members(has, says, D.parameters(inputs), D.bodies(inputs),
    responses)
  +all = List.append(&2, Object.Member(),
    J.when(named, [("operationId", Json.str(id))]), rest)
  Equal.trans(Maybe<&2, Value.Json>,
    Cells.lookup(Object.cells(List.append(&2, Object.Member(), D.grouped(tag), all), Nil{}), "parameters"),
    Members.first_of(all, "parameters"), Defs.unless_empty(Defs.outside(inputs)),
    Operations.past_tags(tag, all, "parameters", {==}),
    Equal.trans(Maybe<&2, Value.Json>, Members.first_of(all, "parameters"),
      Defs.unless_empty(D.parameters(inputs)),
      Defs.unless_empty(Defs.outside(inputs)),
      Equal.trans(Maybe<&2, Value.Json>, Members.first_of(all, "parameters"),
        Members.first_of(rest, "parameters"), Defs.unless_empty(D.parameters(inputs)),
        Operations.past_id(named, id, rest, "parameters", {==}),
        first_parameters(has, says, D.parameters(inputs), D.bodies(inputs),
        responses)),
      Equal.cong(List<&2, Value.Json>, Maybe<&2, Value.Json>,
        xx => Defs.unless_empty(xx), D.parameters(inputs), Defs.outside(inputs),
        outside_same(inputs))))

def Laws.body_told(verb, path, id, says, inputs, status, answer, refused, sends, tag):
  +has = Bool.not(String.is_empty(says))
  +responses = Object.object(D.noted(sends, List.append(&2, Object.Member(),
    D.own(status, answer, inputs, refused), D.declared(refused))))
  +named = Bool.not(String.is_empty(id))
  +rest = Operations.members(has, says, D.parameters(inputs), D.bodies(inputs),
    responses)
  +all = List.append(&2, Object.Member(),
    J.when(named, [("operationId", Json.str(id))]), rest)
  Equal.trans(Maybe<&2, Value.Json>,
    Cells.lookup(Object.cells(List.append(&2, Object.Member(), D.grouped(tag), all), Nil{}), "requestBody"),
    Members.first_of(all, "requestBody"), Defs.body_of(Defs.inside(inputs)),
    Operations.past_tags(tag, all, "requestBody", {==}),
    Equal.trans(Maybe<&2, Value.Json>, Members.first_of(all, "requestBody"),
      said_body(D.body(D.bodies(inputs))), Defs.body_of(Defs.inside(inputs)),
      Equal.trans(Maybe<&2, Value.Json>, Members.first_of(all, "requestBody"),
        Members.first_of(rest, "requestBody"), said_body(D.body(D.bodies(inputs))),
        Operations.past_id(named, id, rest, "requestBody", {==}),
        first_body(has, says, D.parameters(inputs), D.bodies(inputs),
        responses)),
      Equal.trans(Maybe<&2, Value.Json>, said_body(D.body(D.bodies(inputs))),
        Defs.body_of(D.bodies(inputs)), Defs.body_of(Defs.inside(inputs)),
        body_same(D.bodies(inputs)),
        Equal.cong(List<&2, S.Field>, Maybe<&2, Value.Json>,
          xx => Defs.body_of(xx), D.bodies(inputs), Defs.inside(inputs),
          inside_same(inputs)))))

def Laws.parameter_name(_place, _name, _says, _presence, _shape):
  {==}

def Laws.parameter_in(_place, _name, _says, _presence, _shape):
  {==}

def Laws.parameter_required(_place, _name, _says, _presence, _shape):
  {==}

def Laws.parameter_schema(_place, _name, _says, _presence, _shape):
  {==}
