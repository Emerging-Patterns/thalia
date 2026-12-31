# proofs of laws/DocumentTellsTheAnswers.bend
import Base
import ../laws/defs/Media.bend as Media
import ./lemmas/Media.bend as Decided
import ezjson@1.15.0.0/src/value.bend as Value
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/digits.bend as Digits
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/shape.bend as S
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/check.bend as Check
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/bools.bend as Bools
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/objects.bend as Objects
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/text.bend as Text
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/object.bend as Object
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/json_schema.bend as J
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/declared.bend as Shapes
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/defs/objects.bend as Members
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/defs/schemas.bend as Schemas
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/schemas.bend as SchemaFacts
import ../laws/DocumentTellsTheAnswers.bend as Laws
import ../laws/defs/Documents.bend as Defs
import ezjson@1.15.0.0/main.bend as Json
import ../src/input.bend as I
import ../src/document.bend as D
import ../src/declared.bend as Declared
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/number.bend as N
import ./lemmas/Operations.bend as Operations
import ./lemmas/Statuses.bend as Numbers

# the number a text said
def size.of(said: N.Size) -> U32:
  match said:
    case N.Size{value}:
      value
    case _:
      0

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

# the refusals in a document are those of the statement
law declared_same:
  for +refused: List<&2, Declared.Refusal()>
  {D.declared(refused) == Defs.refusals(refused) : List<&2, Object.Member()>}

def declared_same(refused):
  match refused:
    case Nil{}:
      {==}
    case Con{(+status, +says), +more}:
      Equal.cong(List<&2, Object.Member()>, List<&2, Object.Member()>,
        xx => (N.digits(status), Defs.answer_of(says, Json.obj([("$ref",
          Json.str("#/components/schemas/HTTPRefusal"))]))) <> xx,
        D.declared(more), Defs.refusals(more), declared_same(more))

def Laws.responses_told(_verb, _path, id, says, inputs, status, answer, refused, sends, tag):
  +has = Bool.not(String.is_empty(says))
  +responses = Object.object(D.noted(sends, List.append(&2, Object.Member(),
    D.own(status, answer, inputs, refused), D.declared(refused))))
  +named = Bool.not(String.is_empty(id))
  +rest = Operations.members(has, says, D.parameters(inputs),
    D.bodies(inputs), responses)
  +all = List.append(&2, Object.Member(),
    J.when(named, [("operationId", Json.str(id))]), rest)
  %declared_same(refused) :
    {Check.member(Object.object(List.append(&2, Object.Member(), D.grouped(tag), all)), "responses")
      == Some{Object.object(D.noted(sends, List.append(&2, Object.Member(),
        D.own(status, answer, inputs, refused), _)))} : Maybe<&2, Value.Json>}
  Equal.trans(Maybe<&2, Value.Json>, Check.member(Object.object(
      List.append(&2, Object.Member(), D.grouped(tag), all)), "responses"),
    Members.first_of(all, "responses"), Some{responses},
    Operations.past_tags(tag, all, "responses", {==}),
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

def Laws.refusal_told(status, answer, _input, _more, has, other):
  %Equal.sym(Bool, U32.is_eq(status, 422), False{}, other) :
    {D.refusable(_, status, answer) == [(N.digits(status),
        Defs.answer_of("Successful Response",
          J.json_schema(D.shapes(), answer))),
      ("422", Defs.answer_of("Validation Error", Json.obj([("$ref",
        Json.str("#/components/schemas/HTTPValidationError"))])))]
      : List<&2, Object.Member()>}
  %Equal.sym(Bool, Declared.bodiless(status), False{}, has) :
    {[D.succeeded(_, N.digits(status), answer),
      D.answered("422", "Validation Error", D.refusal())] == [(N.digits(status),
        Defs.answer_of("Successful Response",
          J.json_schema(D.shapes(), answer))),
      ("422", Defs.answer_of("Validation Error", Json.obj([("$ref",
        Json.str("#/components/schemas/HTTPValidationError"))])))]
      : List<&2, Object.Member()>}
  {==}

# a status without a body is not 422
law bodiless_other:
  for +status: U32
  for +same: Bool
  for +seen: {U32.is_eq(status, 422) == same : Bool}
  for +none: {Declared.bodiless(status) == True{} : Bool}
  {same == False{} : Bool}

# by the cases of same: 422 has a body
def bodiless_other(status, same, seen, none):
  match same:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(
        Equal.trans(Bool, Declared.bodiless(422), Declared.bodiless(status),
          True{}, Equal.cong(U32, Bool, xx => Declared.bodiless(xx), 422,
            status, Equal.sym(U32, status, 422,
              Text.number_equal(status, 422, seen))), none)))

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
  %Equal.sym(Bool, U32.is_eq(status, 422), False{},
    bodiless_other(status, U32.is_eq(status, 422), {==}, none)) :
    {D.refusable(_, status, answer) == [(N.digits(status),
        Json.obj([("description", Json.str("Successful Response"))])),
      ("422", Defs.answer_of("Validation Error", Json.obj([("$ref",
        Json.str("#/components/schemas/HTTPValidationError"))])))]
      : List<&2, Object.Member()>}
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

def Laws.both_told(status, answer, _input, _more, same):
  %Equal.sym(Bool, U32.is_eq(status, 422), True{}, same) :
    {D.refusable(_, status, answer) == [(N.digits(status),
      Defs.answer_of("Successful Response or Validation Error", Json.obj([
        ("anyOf", Json.arr([J.json_schema(D.shapes(), answer),
          Json.obj([("$ref",
            Json.str("#/components/schemas/HTTPValidationError"))])]))])))]
      : List<&2, Object.Member()>}
  {==}

# only 422 is written "422"
law written_422:
  for +status: U32
  for +same: {String.eq(N.digits(status), "422") == True{} : Bool}
  {U32.is_eq(status, 422) == True{} : Bool}

# the digits of a status say it (ezschema's own_back), and "422" says 422
def written_422(status, same):
  +digits = {Text.text_equal(N.digits(status), "422", same)
    : {N.digits(status) == "422" : String}}
  +said = {Equal.trans(N.Size, N.Size{status},
    N.number(N.digits(status), N.Unread{}), N.Size{422},
    Equal.sym(N.Size, N.number(N.digits(status), N.Unread{}), N.Size{status},
      Digits.own_back(status)),
    Equal.cong(String, N.Size, xx => N.number(xx, N.Unread{}), N.digits(status),
      "422", digits)) : {N.Size{status} == N.Size{422} : N.Size}}
  %Equal.sym(U32, status, 422, Equal.cong(N.Size, U32, xx => size.of(xx),
    N.Size{status}, N.Size{422}, said)) : {U32.is_eq(_, 422) == True{} : Bool}
  {==}

# 422 beside the status that is another
law apart:
  for +status: U32
  for +same: Bool
  for +seen: {String.eq(N.digits(status), "422") == same : Bool}
  for +other: {U32.is_eq(status, 422) == False{} : Bool}
  {same == False{} : Bool}

# by the cases of same, with written_422
def apart(status, same, seen, other):
  match same:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(
        Equal.trans(Bool, False{}, U32.is_eq(status, 422), True{},
          Equal.sym(Bool, U32.is_eq(status, 422), False{}, other),
          written_422(status, seen))))

# the two of a route whose status is another
law two_apart:
  for +bare: Bool
  for +status: U32
  for +answer: S.Shape
  for +differ: {String.eq(N.digits(status), "422") == False{} : Bool}
  {Shapes.distinct(Members.keys([D.succeeded(bare, N.digits(status), answer),
    D.answered("422", "Validation Error", D.refusal())])) == True{} : Bool}

# by the cases of bare
def two_apart(bare, status, answer, differ):
  match bare:
    case True{}:
      %Equal.sym(Bool, String.eq(N.digits(status), "422"), False{}, differ) :
        {Bool.and(Bool.not(Bool.or(_, False{})), True{}) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, String.eq(N.digits(status), "422"), False{}, differ) :
        {Bool.and(Bool.not(Bool.or(_, False{})), True{}) == True{} : Bool}
      {==}

# with inputs, by whether the status is 422
law given_once:
  for +own: Bool
  for +status: U32
  for +answer: S.Shape
  for +seen: {U32.is_eq(status, 422) == own : Bool}
  {Shapes.distinct(Members.keys(D.refusable(own, status, answer))) == True{}
    : Bool}

# by the cases of own
def given_once(own, status, answer, seen):
  match own:
    case True{}:
      {==}
    case False{}:
      two_apart(Declared.bodiless(status), status, answer,
        apart(status, String.eq(N.digits(status), "422"), {==}, seen))

# the one without inputs
law alone_once:
  for +bare: Bool
  for +status: String
  for +answer: S.Shape
  {Shapes.distinct(Members.keys([D.succeeded(bare, status, answer)])) == True{}
    : Bool}

# by the cases of bare
def alone_once(bare, status, answer):
  match bare:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.statuses_once(status, answer, inputs):
  match inputs:
    case Nil{}:
      alone_once(Declared.bodiless(status), N.digits(status), answer)
    case Con{_, _}:
      given_once(U32.is_eq(status, 422), status, answer, {==})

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

# and that of the refusals a route declares
law refused_keys:
  for +refused: List<&2, Declared.Refusal()>
  for +takes: Bool
  {Members.keys(D.refused.named(refused, takes)) == Defs.refusal_name(refused, takes)
    : List<&2, String>}

def refused_keys(refused, takes):
  match refused takes:
    case Nil{} False{}:
      {==}
    case Nil{} True{}:
      {==}
    case Con{_, _} False{}:
      {==}
    case Con{_, _} True{}:
      {==}

# whether or not a route takes a body
law labelled_keys:
  for +refused: List<&2, Declared.Refusal()>
  for +inputs: List<&2, I.Input>
  {Members.keys(D.refused.named(refused, I.body.any(inputs)))
    == Defs.refusal_name(refused, Media.takes_body(inputs)) : List<&2, String>}

# by `takes` and `refused_keys`
def labelled_keys(refused, inputs):
  %Decided.takes(inputs) :
    {Members.keys(D.refused.named(refused, I.body.any(inputs)))
      == Defs.refusal_name(refused, _) : List<&2, String>}
  refused_keys(refused, I.body.any(inputs))

# and those of some routes
law components_keys:
  for +docs: List<&2, D.Doc>
  {Members.keys(D.components(docs)) == Defs.names_of(docs) : List<&2, String>}

def components_keys(docs):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{_, _, _, _, +inputs, _, +answer, +refused, +sends, _}, +more}:
      +shapes = J.named(D.shapes(), answer)
      +put = D.inputs.named(inputs)
      +told = D.refused.named(refused, I.body.any(inputs))
      +after = D.components(more)
      %Equal.sym(List<&2, Object.Member()>,
        List.append(&2, Object.Member(), after, Nil{}), after,
        Numbers.append_none(after)) :
        {Members.keys(List.append(&2, Object.Member(), shapes,
          List.append(&2, Object.Member(), put,
            List.append(&2, Object.Member(), told, _))))
          == Defs.names_of(D.Doc{"", "", "", "", inputs, 0, answer, refused, sends, ""}
            <> more) : List<&2, String>}
      SchemaFacts.keys_both(shapes,
        List.append(&2, Object.Member(), put,
          List.append(&2, Object.Member(), told, after)),
        Schemas.names_in(answer),
        List.append(&2, String, Defs.names_put_in(inputs),
          List.append(&2, String, Defs.refusal_name(refused, Media.takes_body(inputs)),
            Defs.names_of(more))),
        SchemaFacts.named_keys(D.shapes(), answer),
        SchemaFacts.keys_both(put,
          List.append(&2, Object.Member(), told, after),
          Defs.names_put_in(inputs),
          List.append(&2, String, Defs.refusal_name(refused, Media.takes_body(inputs)),
            Defs.names_of(more)),
          inputs_keys(inputs),
          SchemaFacts.keys_both(told, after, Defs.refusal_name(refused, Media.takes_body(inputs)),
            Defs.names_of(more), labelled_keys(refused, inputs), components_keys(more))))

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

def Laws.no_415_told(status, answer, inputs, refused, none):
  %Equal.sym(Bool, I.body.any(inputs), False{},
    Equal.trans(Bool, I.body.any(inputs), Media.takes_body(inputs), False{},
      Decided.takes(inputs), none)) :
    {D.labelled(_, Declared.among(415, Declared.codes(refused)),
      U32.is_eq(status, 415), answer, D.answers(status, answer, inputs))
      == D.answers(status, answer, inputs) : List<&2, Object.Member()>}
  {==}

def Laws.media_told(status, answer, inputs, refused, takes, free, other):
  %Equal.sym(Bool, I.body.any(inputs), True{},
    Equal.trans(Bool, I.body.any(inputs), Media.takes_body(inputs), True{},
      Decided.takes(inputs), takes)) :
    {D.labelled(_, Declared.among(415, Declared.codes(refused)),
      U32.is_eq(status, 415), answer, D.answers(status, answer, inputs))
      == List.append(&2, Object.Member(), D.answers(status, answer, inputs),
        [("415", Defs.answer_of("Unsupported Media Type", Json.obj([("$ref",
          Json.str("#/components/schemas/HTTPRefusal"))])))])
      : List<&2, Object.Member()>}
  %Equal.sym(Bool, Declared.among(415, Declared.codes(refused)), False{}, free) :
    {D.labelled(True{}, _, U32.is_eq(status, 415), answer,
        D.answers(status, answer, inputs))
      == List.append(&2, Object.Member(), D.answers(status, answer, inputs),
        [("415", Defs.answer_of("Unsupported Media Type", Json.obj([("$ref",
          Json.str("#/components/schemas/HTTPRefusal"))])))])
      : List<&2, Object.Member()>}
  %Equal.sym(Bool, U32.is_eq(status, 415), False{}, other) :
    {D.labelled(True{}, False{}, _, answer, D.answers(status, answer, inputs))
      == List.append(&2, Object.Member(), D.answers(status, answer, inputs),
        [("415", Defs.answer_of("Unsupported Media Type", Json.obj([("$ref",
          Json.str("#/components/schemas/HTTPRefusal"))])))])
      : List<&2, Object.Member()>}
  {==}

# a 415 that is declared leaves the answers as they are
law declared_stands:
  for +takes: Bool
  for +own: Bool
  for +answer: S.Shape
  for +answers: List<&2, Object.Member()>
  {D.labelled(takes, True{}, own, answer, answers) == answers
    : List<&2, Object.Member()>}

# by whether there is a body
def declared_stands(takes, own, answer, answers):
  match takes:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.declared_media(status, answer, inputs, refused, told):
  %Equal.sym(Bool, Declared.among(415, Declared.codes(refused)), True{}, told) :
    {D.labelled(I.body.any(inputs), _, U32.is_eq(status, 415), answer,
      D.answers(status, answer, inputs)) == D.answers(status, answer, inputs)
      : List<&2, Object.Member()>}
  declared_stands(I.body.any(inputs), U32.is_eq(status, 415), answer,
    D.answers(status, answer, inputs))

# the one of two under 415, whatever else there is
law own_there:
  for +answer: S.Shape
  for +inputs: List<&2, I.Input>
  {Check.member(Object.object(D.relabelled(answer,
      D.answers(415, answer, inputs))), "415")
    == Some{Defs.answer_of("Successful Response or Unsupported Media Type",
      Json.obj([("anyOf", Json.arr([J.json_schema(D.shapes(), answer),
        Json.obj([("$ref",
          Json.str("#/components/schemas/HTTPRefusal"))])]))]))}
    : Maybe<&2, Value.Json>}

# by whether there are inputs
def own_there(answer, inputs):
  match inputs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def Laws.own_media(answer, inputs, refused, takes, free):
  %Equal.sym(Bool, I.body.any(inputs), True{},
    Equal.trans(Bool, I.body.any(inputs), Media.takes_body(inputs), True{},
      Decided.takes(inputs), takes)) :
    {Check.member(Object.object(D.labelled(_,
      Declared.among(415, Declared.codes(refused)), True{}, answer,
      D.answers(415, answer, inputs))), "415")
      == Some{Defs.answer_of("Successful Response or Unsupported Media Type",
        Json.obj([("anyOf", Json.arr([J.json_schema(D.shapes(), answer),
          Json.obj([("$ref",
            Json.str("#/components/schemas/HTTPRefusal"))])]))]))}
      : Maybe<&2, Value.Json>}
  %Equal.sym(Bool, Declared.among(415, Declared.codes(refused)), False{}, free) :
    {Check.member(Object.object(D.labelled(True{}, _, True{}, answer,
      D.answers(415, answer, inputs))), "415")
      == Some{Defs.answer_of("Successful Response or Unsupported Media Type",
        Json.obj([("anyOf", Json.arr([J.json_schema(D.shapes(), answer),
          Json.obj([("$ref",
            Json.str("#/components/schemas/HTTPRefusal"))])]))]))}
      : Maybe<&2, Value.Json>}
  own_there(answer, inputs)
