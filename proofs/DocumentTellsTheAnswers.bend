# proofs of laws/DocumentTellsTheAnswers.bend
import Base
import ezjson@1.10.0.0/src/value.bend as Value
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/shape.bend as S
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/check.bend as Check
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/facts/bools.bend as Bools
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/facts/objects.bend as Objects
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/facts/text.bend as Text
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/object.bend as Object
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/json_schema.bend as J
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/declared.bend as Shapes
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/facts/defs/objects.bend as Members
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/facts/defs/schemas.bend as Schemas
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/facts/schemas.bend as SchemaFacts
import ../laws/DocumentTellsTheAnswers.bend as Laws
import ../laws/defs/Documents.bend as Defs
import ezjson@1.10.0.0/main.bend as Json
import ../src/input.bend as I
import ../src/document.bend as D
import ../src/declared.bend as Declared
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/number.bend as N
import ./lemmas/Operations.bend as Operations

# the answers are the last members of an operation
law first_responses:
  for +has: Bool
  for +says: String
  for +params: List<&2, Value.Json>
  for +fields: List<&2, S.Field>
  for +responses: Value.Json
  {Members.first_of(Operations.members(has, says, params, fields, responses),
    "responses") == Some{responses} : Maybe<&2, Value.Json>}

def first_responses(has, says, params, fields, responses):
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

def Laws.responses_told(_verb, _path, id, says, inputs, status, answer):
  +has = Bool.not(String.is_empty(says))
  +responses = Object.object(D.answers(status, answer, inputs))
  +named = Bool.not(String.is_empty(id))
  +rest = Operations.members(has, says, D.parameters(inputs),
    D.bodies(inputs), responses)
  +all = List.append(&2, Object.Member(),
    J.when(named, [("operationId", Json.str(id))]), rest)
  Equal.trans(Maybe<&2, Value.Json>, Check.member(Object.object(all), "responses"),
    Members.first_of(all, "responses"), Some{responses},
    Objects.object_first(all, "responses"),
    Equal.trans(Maybe<&2, Value.Json>, Members.first_of(all, "responses"),
        Members.first_of(rest, "responses"), Some{responses},
        Operations.past_id(named, id, rest, "responses", {==}),
        first_responses(has, says, D.parameters(inputs), D.bodies(inputs),
      responses)))

def Laws.status_told(status, answer, has):
  %Equal.sym(Bool, Declared.bodiless(status), False{}, has) :
    {[D.succeeded(_, N.digits(status), answer)] == [(N.digits(status),
      Defs.answer_of("Successful Response",
        J.json_schema(D.shapes(), answer)))] : List<&2, Object.Member()>}
  {==}

def Laws.refusal_told(status, answer, _input, _more, has):
  %Equal.sym(Bool, Declared.bodiless(status), False{}, has) :
    {[D.succeeded(_, N.digits(status), answer),
      D.answered("422", "Validation Error", D.refusal())] == [(N.digits(status),
        Defs.answer_of("Successful Response",
          J.json_schema(D.shapes(), answer))),
      ("422", Defs.answer_of("Validation Error", Json.obj([("$ref",
        Json.str("#/components/schemas/HTTPValidationError"))])))]
      : List<&2, Object.Member()>}
  {==}

# without inputs
law bodiless_alone:
  for +status: U32
  for +answer: S.Shape
  for +none: {Declared.bodiless(status) == True{} : Bool}
  {D.answers(status, answer, Nil{}) == [(N.digits(status),
    Json.obj([("description", Json.str("Successful Response"))]))]
    : List<&2, Object.Member()>}

def bodiless_alone(status, answer, none):
  %Equal.sym(Bool, Declared.bodiless(status), True{}, none) :
    {[D.succeeded(_, N.digits(status), answer)] == [(N.digits(status),
      Json.obj([("description", Json.str("Successful Response"))]))]
      : List<&2, Object.Member()>}
  {==}

# with them
law bodiless_given:
  for +status: U32
  for +answer: S.Shape
  for +input: I.Input
  for +more: List<&2, I.Input>
  for +none: {Declared.bodiless(status) == True{} : Bool}
  {D.answers(status, answer, input <> more) == [(N.digits(status),
      Json.obj([("description", Json.str("Successful Response"))])),
    ("422", Defs.answer_of("Validation Error", Json.obj([("$ref",
      Json.str("#/components/schemas/HTTPValidationError"))])))]
    : List<&2, Object.Member()>}

def bodiless_given(status, answer, input, more, none):
  %Equal.sym(Bool, Declared.bodiless(status), True{}, none) :
    {[D.succeeded(_, N.digits(status), answer),
      D.answered("422", "Validation Error", D.refusal())] == [(N.digits(status),
        Json.obj([("description", Json.str("Successful Response"))])),
      ("422", Defs.answer_of("Validation Error", Json.obj([("$ref",
        Json.str("#/components/schemas/HTTPValidationError"))])))]
      : List<&2, Object.Member()>}
  {==}

def Laws.bodiless_told(status, answer, input, more, none):
  (bodiless_alone(status, answer, none),
    bodiless_given(status, answer, input, more, none))

def Laws.components_there(_title, _version, _docs):
  {==}

# --- names ---

# so have those of some inputs
law inputs_keys:
  for +inputs: List<&2, I.Input>
  {Members.keys(D.inputs.named(inputs)) == Defs.names_put_in(inputs)
    : List<&2, String>}

def inputs_keys(inputs):
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{_, S.Field{_, _, _, +shape}}, +more}:
      SchemaFacts.keys_both(J.named(D.shapes(), shape), D.inputs.named(more),
        Schemas.names_in(shape), Defs.names_put_in(more),
        SchemaFacts.named_keys(D.shapes(), shape), inputs_keys(more))

# nothing after a list leaves it
law append_none:
  for +members: List<&2, Object.Member()>
  {List.append(&2, Object.Member(), members, Nil{}) == members
    : List<&2, Object.Member()>}

def append_none(members):
  match members:
    case Nil{}:
      {==}
    case Con{+member, +more}:
      Equal.cong(List<&2, Object.Member()>, List<&2, Object.Member()>,
        xx => member <> xx, List.append(&2, Object.Member(), more, Nil{}), more,
        append_none(more))

# and those of some routes
law components_keys:
  for +docs: List<&2, D.Doc>
  {Members.keys(D.components(docs)) == Defs.names_of(docs) : List<&2, String>}

def components_keys(docs):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{_, _, _, _, +inputs, _, +answer}, +more}:
      %Equal.sym(List<&2, Object.Member()>,
        List.append(&2, Object.Member(), D.components(more), Nil{}),
        D.components(more), append_none(D.components(more))) :
        {Members.keys(List.append(&2, Object.Member(), J.named(D.shapes(), answer),
          List.append(&2, Object.Member(), D.inputs.named(inputs), _)))
          == Defs.names_of(D.Doc{"", "", "", "", inputs, 0, answer} <> more)
          : List<&2, String>}
      SchemaFacts.keys_both(J.named(D.shapes(), answer),
        List.append(&2, Object.Member(), D.inputs.named(inputs), D.components(more)),
        Schemas.names_in(answer),
        List.append(&2, String, Defs.names_put_in(inputs), Defs.names_of(more)),
        SchemaFacts.named_keys(D.shapes(), answer),
        SchemaFacts.keys_both(D.inputs.named(inputs), D.components(more),
          Defs.names_put_in(inputs), Defs.names_of(more), inputs_keys(inputs),
          components_keys(more)))

# a member before others, once it is named whether it is the one
law one_there:
  for +same: Bool
  for +value: Value.Json
  for +rest: Maybe<&2, Value.Json>
  for +others: Bool
  for +has: {Bool.or(same, others) == True{} : Bool}
  for ih: @+hh: {others == True{} : Bool}
    -> {Maybe.is_some(&2, Value.Json, rest) == True{} : Bool}
  {Maybe.is_some(&2, Value.Json,
    Bool.pick(Maybe<&2, Value.Json>, same, Some{value}, rest)) == True{}
    : Bool}

def one_there(same, value, rest, others, has, ih):
  match same:
    case True{}:
      {==}
    case False{}:
      ih(has)

# there is a first of every name there is
law first_there:
  for +members: List<&2, Object.Member()>
  for +name: String
  for +has: {Shapes.has(name, Members.keys(members)) == True{} : Bool}
  {Maybe.is_some(&2, Value.Json, Members.first_of(members, name)) == True{}
    : Bool}

def first_there(members, name, has):
  match members:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(has))
    case Con{Tuple{+other, +value}, +more}:
      one_there(String.eq(other, name), value, Members.first_of(more, name),
        Shapes.has(name, Members.keys(more)),
        Equal.trans(Bool,
          Bool.or(String.eq(other, name), Shapes.has(name, Members.keys(more))),
          Bool.or(String.eq(name, other), Shapes.has(name, Members.keys(more))),
          True{}, Equal.cong(Bool, Bool,
            xx => Bool.or(xx, Shapes.has(name, Members.keys(more))),
            String.eq(other, name), String.eq(name, other),
            Text.same_back(other, name)), has),
        hh => first_there(more, name, hh))

def Laws.names_there(docs, name, has):
  %Equal.sym(Maybe<&2, Value.Json>,
    Check.member(Object.object(D.components(docs)), name),
    Members.first_of(D.components(docs), name),
    Objects.object_first(D.components(docs), name)) :
    {Maybe.is_some(&2, Value.Json, _) == True{} : Bool}
  first_there(D.components(docs), name, Equal.trans(Bool,
    Shapes.has(name, Members.keys(D.components(docs))),
    Shapes.has(name, Defs.names_of(docs)), True{},
    Equal.cong(List<&2, String>, Bool, xx => Shapes.has(name, xx),
      Members.keys(D.components(docs)), Defs.names_of(docs), components_keys(docs)),
    has))

def Laws.named_told(_name, _of):
  {==}
