# proofs of laws/DocumentTellsTheInputs.bend
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ../laws/DocumentTellsTheInputs.bend as Laws
import ../laws/defs/Documents.bend as Defs
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/input.bend as I
import ../src/document.bend as D
import ./lemmas/Cells.bend as Cells
import ./lemmas/Objects.bend as Objects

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
    case Con{I.Input{I.Body{}, +field}, +more}:
      Equal.cong(List<&2, S.Field>, List<&2, S.Field>, xx => field <> xx,
        D.bodies(more), Defs.inside(more), inside_same(more))

# --- records ---

# one more field in the schema of a record
law field_told:
  for +presence: S.Presence
  for +name: String
  for +says: String
  for +shape: S.Shape
  for +more: List<&2, S.Field>
  {D.with.field(name, D.is_needed(presence),
    D.extend(D.shown(presence, D.schema(shape)), D.said(says)),
    Defs.record_of(more, Value.JNil{}))
    == Defs.record_of(S.Field{name, says, presence, shape} <> more,
      Value.JNil{}) : Value.Json}

def field_told(presence, name, says, shape, more):
  match presence:
    case S.Needed{}:
      {==}
    case S.Optional{}:
      {==}
    case S.Or{_}:
      {==}

def Laws.record_told(fields):
  match fields:
    case Nil{}:
      {==}
    case Con{S.Field{+name, +says, +presence, +shape}, +more}:
      %Equal.sym(Value.Json, D.schema(S.record(more)),
        Defs.record_of(more, Value.JNil{}), Laws.record_told(more)) :
        {D.with.field(name, D.is_needed(presence),
          D.extend(D.shown(presence, D.schema(shape)), D.said(says)), _)
          == Defs.record_of(S.Field{name, says, presence, shape} <> more,
            Value.JNil{}) : Value.Json}
      field_told(presence, name, says, shape, more)

# --- operations ---

# what the first body there is says
def said_body(members: List<&2, D.Member()>) -> Maybe<&2, Value.Json>:
  Defs.first_of(members, "requestBody")

# the body, in the words of its fields
law body_same:
  for +fields: List<&2, S.Field>
  {said_body(D.body(fields)) == Defs.body_of(fields) : Maybe<&2, Value.Json>}

def body_same(fields):
  match fields:
    case Nil{}:
      {==}
    case Con{+field, +more}:
      %Equal.sym(Value.Json, D.schema(S.record(field <> more)),
        Defs.record_of(field <> more, Value.JNil{}),
        Laws.record_told(field <> more)) :
        {Some{D.object([("required", Json.bool(True{})), D.content(D.extend(_,
          [("additionalProperties", Json.bool(False{}))]))])}
          == Defs.body_of(field <> more) : Maybe<&2, Value.Json>}
      {==}

# the members of an operation, for texts and lists that are there or not
def members(
  id: String,
  has: Bool,
  says: String,
  params: List<&2, Value.Json>,
  fields: List<&2, S.Field>,
  responses: Value.Json
) -> List<&2, D.Member()>:
  ("operationId", Json.str(id)) <> List.concat(&2, D.Member(),
    [D.when(has, [("description", Json.str(says))]), D.given(params),
      D.body(fields), [("responses", responses)]])

# its parameters
law first_parameters:
  for +id: String
  for +has: Bool
  for +says: String
  for +params: List<&2, Value.Json>
  for +fields: List<&2, S.Field>
  for +responses: Value.Json
  {Defs.first_of(members(id, has, says, params, fields, responses),
    "parameters") == Defs.unless_empty(params) : Maybe<&2, Value.Json>}

def first_parameters(id, has, says, params, fields, responses):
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
  for +id: String
  for +has: Bool
  for +says: String
  for +params: List<&2, Value.Json>
  for +fields: List<&2, S.Field>
  for +responses: Value.Json
  {Defs.first_of(members(id, has, says, params, fields, responses),
    "requestBody") == said_body(D.body(fields)) : Maybe<&2, Value.Json>}

def first_body(id, has, says, params, fields, responses):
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

def Laws.parameters_told(verb, path, id, says, inputs, status, answer):
  +has = Bool.not(String.is_empty(says))
  +responses = D.object(D.answers(status, answer, inputs))
  +all = members(id, has, says, D.parameters(inputs), D.bodies(inputs),
    responses)
  Equal.trans(Maybe<&2, Value.Json>,
    Cells.lookup(D.cells(all, Nil{}), "parameters"),
    Defs.first_of(all, "parameters"), Defs.unless_empty(Defs.outside(inputs)),
    Objects.object_first(all, "parameters"),
    Equal.trans(Maybe<&2, Value.Json>, Defs.first_of(all, "parameters"),
      Defs.unless_empty(D.parameters(inputs)),
      Defs.unless_empty(Defs.outside(inputs)),
      first_parameters(id, has, says, D.parameters(inputs), D.bodies(inputs),
        responses),
      Equal.cong(List<&2, Value.Json>, Maybe<&2, Value.Json>,
        xx => Defs.unless_empty(xx), D.parameters(inputs), Defs.outside(inputs),
        outside_same(inputs))))

def Laws.body_told(verb, path, id, says, inputs, status, answer):
  +has = Bool.not(String.is_empty(says))
  +responses = D.object(D.answers(status, answer, inputs))
  +all = members(id, has, says, D.parameters(inputs), D.bodies(inputs),
    responses)
  Equal.trans(Maybe<&2, Value.Json>,
    Cells.lookup(D.cells(all, Nil{}), "requestBody"),
    Defs.first_of(all, "requestBody"), Defs.body_of(Defs.inside(inputs)),
    Objects.object_first(all, "requestBody"),
    Equal.trans(Maybe<&2, Value.Json>, Defs.first_of(all, "requestBody"),
      said_body(D.body(D.bodies(inputs))), Defs.body_of(Defs.inside(inputs)),
      first_body(id, has, says, D.parameters(inputs), D.bodies(inputs),
        responses),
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

def Laws.needed_is(_value):
  ({==}, ({==}, {==}))
