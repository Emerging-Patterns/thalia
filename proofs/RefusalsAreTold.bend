# proofs of laws/RefusalsAreTold.bend
import Base
import ./lemmas/Words.bend as Words
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0xb8685a1199becb25163d4313eaae360a/src/shape.bend as S
import 0xb8685a1199becb25163d4313eaae360a/src/check.bend as Check
import 0xb8685a1199becb25163d4313eaae360a/src/object.bend as Object
import 0xb8685a1199becb25163d4313eaae360a/src/json_schema.bend as J
import 0xb8685a1199becb25163d4313eaae360a/src/number.bend as N
import 0xb8685a1199becb25163d4313eaae360a/src/declared.bend as Shapes
import 0xb8685a1199becb25163d4313eaae360a/src/facts/bools.bend as Bools
import 0xb8685a1199becb25163d4313eaae360a/src/facts/objects.bend as Objects
import 0xb8685a1199becb25163d4313eaae360a/src/facts/schemas.bend as SchemaFacts
import 0xb8685a1199becb25163d4313eaae360a/src/facts/text.bend as Text
import 0xb8685a1199becb25163d4313eaae360a/src/facts/defs/objects.bend as Members
import ../laws/RefusalsAreTold.bend as Laws
import ../laws/defs/Documents.bend as Defs
import ../laws/defs/Refusals.bend as Refusals
import ../src/input.bend as I
import ../main.bend as T
import ../src/route.bend as R
import ../src/document.bend as D
import ../src/declared.bend as Declared
import ./lemmas/Operations.bend as Operations
import ./lemmas/Statuses.bend as Numbers

def Laws.refusals_kept(
  _refused,
  _sends,
  _tag,
  _verb,
  _path,
  _id,
  _says,
  _inputs,
  _status,
  _answer,
  _had,
  _run
):
  {==}

# the last member doesn't change what is found under another name
law last_apart:
  for +members: List<&2, Object.Member()>
  for +one: Value.Json
  for +two: Value.Json
  for +name: String
  for +differ: {String.eq("responses", name) == False{} : Bool}
  {Members.first_of(List.append(&2, Object.Member(), members,
      [("responses", one)]), name)
    == Members.first_of(List.append(&2, Object.Member(), members,
      [("responses", two)]), name) : Maybe<&2, Value.Json>}

def last_apart(members, one, two, name, differ):
  match members:
    case Nil{}:
      %Equal.sym(Bool, String.eq("responses", name), False{}, differ) :
        {Bool.pick(Maybe<&2, Value.Json>, _, Some{one}, None{})
          == Bool.pick(Maybe<&2, Value.Json>, _, Some{two}, None{})
          : Maybe<&2, Value.Json>}
      {==}
    case Con{Tuple{+other, +value}, +more}:
      Equal.cong(Maybe<&2, Value.Json>, Maybe<&2, Value.Json>,
        xx => Bool.pick(Maybe<&2, Value.Json>, String.eq(other, name),
          Some{value}, xx),
        Members.first_of(List.append(&2, Object.Member(), more,
          [("responses", one)]), name),
        Members.first_of(List.append(&2, Object.Member(), more,
          [("responses", two)]), name),
        last_apart(more, one, two, name, differ))

# the members of an operation before its answers
def before(
  named: Bool,
  id: String,
  has: Bool,
  says: String,
  params: List<&2, Value.Json>,
  fields: List<&2, S.Field>
) -> List<&2, Object.Member()>:
  List.append(&2, Object.Member(), J.when(named, [("operationId", Json.str(id))]),
    List.append(&2, Object.Member(), J.when(has, [("description", Json.str(says))]),
      List.append(&2, Object.Member(), D.given(params), D.body(fields))))

# the members of an operation are those before its answers, and them
law split:
  for +named: Bool
  for +id: String
  for +has: Bool
  for +says: String
  for +params: List<&2, Value.Json>
  for +fields: List<&2, S.Field>
  for +responses: Value.Json
  {List.append(&2, Object.Member(), J.when(named, [("operationId", Json.str(id))]),
      Operations.members(has, says, params, fields, responses))
    == List.append(&2, Object.Member(),
      before(named, id, has, says, params, fields), [("responses", responses)])
    : List<&2, Object.Member()>}

def split(named, id, has, says, params, fields, responses):
  match named has params fields:
    case True{} True{} Nil{} Nil{}:
      {==}
    case True{} True{} Nil{} Con{_, _}:
      {==}
    case True{} True{} Con{_, _} Nil{}:
      {==}
    case True{} True{} Con{_, _} Con{_, _}:
      {==}
    case True{} False{} Nil{} Nil{}:
      {==}
    case True{} False{} Nil{} Con{_, _}:
      {==}
    case True{} False{} Con{_, _} Nil{}:
      {==}
    case True{} False{} Con{_, _} Con{_, _}:
      {==}
    case False{} True{} Nil{} Nil{}:
      {==}
    case False{} True{} Nil{} Con{_, _}:
      {==}
    case False{} True{} Con{_, _} Nil{}:
      {==}
    case False{} True{} Con{_, _} Con{_, _}:
      {==}
    case False{} False{} Nil{} Nil{}:
      {==}
    case False{} False{} Nil{} Con{_, _}:
      {==}
    case False{} False{} Con{_, _} Nil{}:
      {==}
    case False{} False{} Con{_, _} Con{_, _}:
      {==}

# a member of an operation of another name is found before its answers
law found:
  for +named: Bool
  for +id: String
  for +has: Bool
  for +says: String
  for +params: List<&2, Value.Json>
  for +fields: List<&2, S.Field>
  for +responses: Value.Json
  for +name: String
  {Check.member(Object.object(List.append(&2, Object.Member(),
      J.when(named, [("operationId", Json.str(id))]),
      Operations.members(has, says, params, fields, responses))), name)
    == Members.first_of(List.append(&2, Object.Member(),
      before(named, id, has, says, params, fields), [("responses", responses)]),
      name) : Maybe<&2, Value.Json>}

def found(named, id, has, says, params, fields, responses, name):
  +all = List.append(&2, Object.Member(),
    J.when(named, [("operationId", Json.str(id))]),
    Operations.members(has, says, params, fields, responses))
  Equal.trans(Maybe<&2, Value.Json>, Check.member(Object.object(all), name),
    Members.first_of(all, name),
    Members.first_of(List.append(&2, Object.Member(),
      before(named, id, has, says, params, fields), [("responses", responses)]),
      name),
    Objects.object_first(all, name),
    Equal.cong(List<&2, Object.Member()>, Maybe<&2, Value.Json>,
      xx => Members.first_of(xx, name), all,
      List.append(&2, Object.Member(),
        before(named, id, has, says, params, fields),
        [("responses", responses)]),
      split(named, id, has, says, params, fields, responses)))

# the group before two lists of members leaves a name found the same in them
law under_group:
  for +tag: String
  for +one: List<&2, Object.Member()>
  for +two: List<&2, Object.Member()>
  for +name: String
  for +same: {Members.first_of(one, name) == Members.first_of(two, name)
    : Maybe<&2, Value.Json>}
  {Members.first_of(List.append(&2, Object.Member(), D.grouped(tag), one), name)
    == Members.first_of(List.append(&2, Object.Member(), D.grouped(tag), two),
      name) : Maybe<&2, Value.Json>}

def under_group(tag, one, two, name, same):
  match tag:
    case SNil{}:
      same
    case SCon{+char, +more}:
      Equal.cong(Maybe<&2, Value.Json>, Maybe<&2, Value.Json>,
        xx => Bool.pick(Maybe<&2, Value.Json>, String.eq("tags", name),
          Some{Json.arr([Json.str(SCon{char, more})])}, xx),
        Members.first_of(one, name), Members.first_of(two, name), same)

# `found`, of an operation with its group
law found_grouped:
  for +tag: String
  for +named: Bool
  for +id: String
  for +has: Bool
  for +says: String
  for +params: List<&2, Value.Json>
  for +fields: List<&2, S.Field>
  for +responses: Value.Json
  for +name: String
  {Check.member(Object.object(List.append(&2, Object.Member(), D.grouped(tag),
      List.append(&2, Object.Member(),
        J.when(named, [("operationId", Json.str(id))]),
        Operations.members(has, says, params, fields, responses)))), name)
    == Members.first_of(List.append(&2, Object.Member(), D.grouped(tag),
      List.append(&2, Object.Member(),
        before(named, id, has, says, params, fields),
        [("responses", responses)])), name) : Maybe<&2, Value.Json>}

def found_grouped(tag, named, id, has, says, params, fields, responses, name):
  +own = List.append(&2, Object.Member(),
    J.when(named, [("operationId", Json.str(id))]),
    Operations.members(has, says, params, fields, responses))
  +split_up = List.append(&2, Object.Member(),
    before(named, id, has, says, params, fields), [("responses", responses)])
  +all = List.append(&2, Object.Member(), D.grouped(tag), own)
  Equal.trans(Maybe<&2, Value.Json>, Check.member(Object.object(all), name),
    Members.first_of(all, name),
    Members.first_of(List.append(&2, Object.Member(), D.grouped(tag),
      split_up), name),
    Objects.object_first(all, name),
    under_group(tag, own, split_up, name, Equal.trans(Maybe<&2, Value.Json>,
      Members.first_of(own, name), Check.member(Object.object(own), name),
      Members.first_of(split_up, name),
      Equal.sym(Maybe<&2, Value.Json>, Check.member(Object.object(own), name),
        Members.first_of(own, name), Objects.object_first(own, name)),
      found(named, id, has, says, params, fields, responses, name))))

def Laws.rest_unchanged(_verb, _path, id, says, inputs, status, answer, refused, sends, tag, name, differ):
  +named = Bool.not(String.is_empty(id))
  +has = Bool.not(String.is_empty(says))
  +params = D.parameters(inputs)
  +fields = D.bodies(inputs)
  +one = Object.object(D.noted(sends, List.append(&2, Object.Member(),
    D.own(status, answer, inputs, refused), D.declared(refused))))
  +two = Object.object(D.noted([], List.append(&2, Object.Member(),
    D.own(status, answer, inputs, []), D.declared([]))))
  +lead = before(named, id, has, says, params, fields)
  +group = D.grouped(tag)
  +first = Members.first_of(List.append(&2, Object.Member(), group,
    List.append(&2, Object.Member(), lead, [("responses", one)])), name)
  +second = Members.first_of(List.append(&2, Object.Member(), group,
    List.append(&2, Object.Member(), lead, [("responses", two)])), name)
  +left = Check.member(Object.object(List.append(&2, Object.Member(), group,
    List.append(&2, Object.Member(),
      J.when(named, [("operationId", Json.str(id))]),
      Operations.members(has, says, params, fields, one)))), name)
  +right = Check.member(Object.object(List.append(&2, Object.Member(), group,
    List.append(&2, Object.Member(),
      J.when(named, [("operationId", Json.str(id))]),
      Operations.members(has, says, params, fields, two)))), name)
  Equal.trans(Maybe<&2, Value.Json>, left, first, right,
    found_grouped(tag, named, id, has, says, params, fields, one, name),
    Equal.trans(Maybe<&2, Value.Json>, first, second, right,
      under_group(tag,
        List.append(&2, Object.Member(), lead, [("responses", one)]),
        List.append(&2, Object.Member(), lead, [("responses", two)]), name,
        last_apart(lead, one, two, name, differ)),
      Equal.sym(Maybe<&2, Value.Json>, right, second,
        found_grouped(tag, named, id, has, says, params, fields, two, name))))

def Laws.component_told(_verb, _path, _id, _says, _inputs, _status, _answer, _one, _more, after, sends, _tag):
  %Equal.sym(List<&2, Object.Member()>,
    List.append(&2, Object.Member(), D.components(after), Nil{}),
    D.components(after), Numbers.append_none(D.components(after))) :
    {List.append(&2, Object.Member(), J.named(D.shapes(), _answer),
      List.append(&2, Object.Member(), D.inputs.named(_inputs),
        List.append(&2, Object.Member(), [("HTTPRefusal", Refusals.shape())], _)))
      == List.append(&2, Object.Member(), J.named(D.shapes(), _answer),
        List.append(&2, Object.Member(), D.inputs.named(_inputs),
          List.append(&2, Object.Member(), [("HTTPRefusal", Refusals.shape())],
            _))) : List<&2, Object.Member()>}
  {==}

# the statuses as the document writes them
def written(statuses: List<&2, U32>) -> List<&2, String>:
  match statuses:
    case Nil{}:
      Nil{}
    case Con{status, more}:
      N.digits(status) <> written(more)

# the answers to refusals are under those
law written_keys:
  for +refused: List<&2, Declared.Refusal()>
  {Members.keys(Defs.refusals(refused)) == written(Declared.codes(refused))
    : List<&2, String>}

def written_keys(refused):
  match refused:
    case Nil{}:
      {==}
    case Con{Tuple{+status, _}, +more}:
      Equal.cong(List<&2, String>, List<&2, String>,
        xx => N.digits(status) <> xx, Members.keys(Defs.refusals(more)),
        written(Declared.codes(more)), written_keys(more))

# a status that is none of these is written as none of them is
law not_written:
  for +status: U32
  for +statuses: List<&2, U32>
  for +none: {Declared.among(status, statuses) == False{} : Bool}
  {Shapes.has(N.digits(status), written(statuses)) == False{} : Bool}

def not_written(status, statuses, none):
  match statuses:
    case Nil{}:
      {==}
    case Con{+one, +more}:
      %Equal.sym(Bool, String.eq(N.digits(status), N.digits(one)), False{},
        Numbers.written_apart(status, one, Numbers.apart_back(one, status,
          Bools.neither_left(U32.is_eq(one, status),
            Declared.among(status, more), none)))) :
        {Bool.or(_, Shapes.has(N.digits(status), written(more))) == False{}
          : Bool}
      not_written(status, more, Bools.neither_right(U32.is_eq(one, status),
        Declared.among(status, more), none))

# statuses that are each once are written so
law written_once:
  for +statuses: List<&2, U32>
  for +once: {Declared.single(statuses) == True{} : Bool}
  {Shapes.distinct(written(statuses)) == True{} : Bool}

def written_once(statuses, once):
  match statuses:
    case Nil{}:
      {==}
    case Con{+status, +more}:
      %Equal.sym(Bool, Shapes.has(N.digits(status), written(more)), False{},
        not_written(status, more, Bools.not_true(Declared.among(status, more),
          Bools.left(Bool.not(Declared.among(status, more)),
            Declared.single(more), once)))) :
        {Bool.and(Bool.not(_), Shapes.distinct(written(more))) == True{} : Bool}
      written_once(more, Bools.right(Bool.not(Declared.among(status, more)),
        Declared.single(more), once))

# one more status before those
law once_more:
  for +name: String
  for +names: List<&2, String>
  for +free: {Shapes.has(name, names) == False{} : Bool}
  for +once: {Shapes.distinct(names) == True{} : Bool}
  {Bool.and(Bool.not(Shapes.has(name, names)), Shapes.distinct(names)) == True{}
    : Bool}

def once_more(name, names, free, once):
  %Equal.sym(Bool, Shapes.has(name, names), False{}, free) :
    {Bool.and(Bool.not(_), Shapes.distinct(names)) == True{} : Bool}
  once

# the answers of the route itself before those of its refusals
law both_once:
  for +bare: Bool
  for +status: U32
  for +answer: S.Shape
  for +names: List<&2, String>
  for +own: {Shapes.has(N.digits(status), names) == False{} : Bool}
  for +once: {Shapes.distinct(names) == True{} : Bool}
  {Shapes.distinct(List.append(&2, String,
    Members.keys([D.succeeded(bare, N.digits(status), answer)]), names))
    == True{} : Bool}

def both_once(bare, status, answer, names, own, once):
  match bare:
    case True{}:
      once_more(N.digits(status), names, own, once)
    case False{}:
      once_more(N.digits(status), names, own, once)

# and when it has inputs, by whether its status is 422
law asked_once:
  for +both: Bool
  for +status: U32
  for +answer: S.Shape
  for +names: List<&2, String>
  for +seen: {U32.is_eq(status, 422) == both : Bool}
  for +own: {Shapes.has(N.digits(status), names) == False{} : Bool}
  for +errors: {Shapes.has("422", names) == False{} : Bool}
  for +once: {Shapes.distinct(names) == True{} : Bool}
  {Shapes.distinct(List.append(&2, String,
    Members.keys(D.refusable(both, status, answer)), names)) == True{} : Bool}

# the two of a route whose status is another, before its refusals
law two_once:
  for +bare: Bool
  for +status: U32
  for +answer: S.Shape
  for +names: List<&2, String>
  for +differ: {String.eq(N.digits(status), "422") == False{} : Bool}
  for +own: {Shapes.has(N.digits(status), names) == False{} : Bool}
  for +errors: {Shapes.has("422", names) == False{} : Bool}
  for +once: {Shapes.distinct(names) == True{} : Bool}
  {Shapes.distinct(List.append(&2, String,
    Members.keys([D.succeeded(bare, N.digits(status), answer),
      D.answered("422", "Validation Error", D.refusal())]), names)) == True{}
    : Bool}

def two_once(bare, status, answer, names, differ, own, errors, once):
  match bare:
    case True{}:
      %Equal.sym(Bool, String.eq(N.digits(status), "422"), False{}, differ) :
        {Bool.and(Bool.not(Bool.or(_, Shapes.has(N.digits(status), names))),
          Bool.and(Bool.not(Shapes.has("422", names)), Shapes.distinct(names)))
          == True{} : Bool}
      %Equal.sym(Bool, Shapes.has(N.digits(status), names), False{}, own) :
        {Bool.and(Bool.not(_), Bool.and(Bool.not(Shapes.has("422", names)),
          Shapes.distinct(names))) == True{} : Bool}
      once_more("422", names, errors, once)
    case False{}:
      %Equal.sym(Bool, String.eq(N.digits(status), "422"), False{}, differ) :
        {Bool.and(Bool.not(Bool.or(_, Shapes.has(N.digits(status), names))),
          Bool.and(Bool.not(Shapes.has("422", names)), Shapes.distinct(names)))
          == True{} : Bool}
      %Equal.sym(Bool, Shapes.has(N.digits(status), names), False{}, own) :
        {Bool.and(Bool.not(_), Bool.and(Bool.not(Shapes.has("422", names)),
          Shapes.distinct(names))) == True{} : Bool}
      once_more("422", names, errors, once)

def asked_once(both, status, answer, names, seen, own, errors, once):
  match both:
    case True{}:
      once_more(N.digits(status), names, own, once)
    case False{}:
      two_once(Declared.bodiless(status), status, answer, names,
        Numbers.written_apart(status, 422, seen), own, errors, once)

# the four of a list that is declared right
law parts:
  for +errors: Bool
  for +other: Bool
  for +unclaimed: Bool
  for +once: Bool
  for +sound: {Declared.misrefused.on(errors, other, unclaimed, once) == None{}
    : Maybe<&2, String>}
  ({errors == True{} : Bool} & {other == True{} : Bool}
    & {unclaimed == True{} : Bool} & {once == True{} : Bool})

def parts(errors, other, unclaimed, once, sound):
  match errors other unclaimed once:
    case False{} _ _ _:
      Empty.absurd(({False{} == True{} : Bool} & {other == True{} : Bool}
        & {unclaimed == True{} : Bool} & {once == True{} : Bool}),
        Refusals.impossible("a refusal's status is not 400 to 599", sound))
    case True{} False{} _ _:
      Empty.absurd(({True{} == True{} : Bool} & {False{} == True{} : Bool}
        & {unclaimed == True{} : Bool} & {once == True{} : Bool}),
        Refusals.impossible(
          "a refusal has the status of the route's own answer", sound))
    case True{} True{} False{} _:
      Empty.absurd(({True{} == True{} : Bool} & {True{} == True{} : Bool}
        & {False{} == True{} : Bool} & {once == True{} : Bool}),
        Refusals.impossible(
          "422 is the answer to a request that doesn't fit, so a route with inputs can't declare it",
          sound))
    case True{} True{} True{} False{}:
      Empty.absurd(({True{} == True{} : Bool} & {True{} == True{} : Bool}
        & {True{} == True{} : Bool} & {False{} == True{} : Bool}),
        Refusals.impossible("a refusal's status is declared twice", sound))
    case True{} True{} True{} True{}:
      ({==}, {==}, {==}, {==})

# the refusals of a route with inputs have no 422
law errors_free:
  for +input: I.Input
  for +more: List<&2, I.Input>
  for +statuses: List<&2, U32>
  for +unclaimed: {Bool.or(Declared.unasked(input <> more),
    Bool.not(Declared.among(422, statuses))) == True{} : Bool}
  {Shapes.has("422", written(statuses)) == False{} : Bool}

def errors_free(input, more, statuses, unclaimed):
  not_written(422, statuses, Bools.not_true(Declared.among(422, statuses),
    unclaimed))

# the answers of a route, by whether it has inputs
law answers_once:
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for +statuses: List<&2, U32>
  for +own: {Shapes.has(N.digits(status), written(statuses)) == False{} : Bool}
  for +once: {Shapes.distinct(written(statuses)) == True{} : Bool}
  for +unclaimed: {Bool.or(Declared.unasked(inputs),
    Bool.not(Declared.among(422, statuses))) == True{} : Bool}
  {Shapes.distinct(List.append(&2, String,
    Members.keys(D.answers(status, answer, inputs)), written(statuses)))
    == True{} : Bool}

def answers_once(inputs, status, answer, statuses, own, once, unclaimed):
  match inputs:
    case Nil{}:
      both_once(Declared.bodiless(status), status, answer, written(statuses),
        own, once)
    case Con{+input, +more}:
      asked_once(U32.is_eq(status, 422), status, answer, written(statuses),
        {==}, own, errors_free(input, more, statuses, unclaimed), once)

# the four that hold of the refusals of a route that is declared right
def Sound(
  status: U32,
  inputs: List<&2, I.Input>,
  +statuses: List<&2, U32>
) -> Type:
  ({Declared.refusing(statuses) == True{} : Bool}
    & {Bool.not(Declared.among(status, statuses)) == True{} : Bool}
    & {Bool.or(Declared.unasked(inputs),
      Bool.not(Declared.among(422, statuses))) == True{} : Bool}
    & {Declared.single(statuses) == True{} : Bool})

# they do, of a list that is declared right
law sound_is:
  for +status: U32
  for +inputs: List<&2, I.Input>
  for +refused: List<&2, Declared.Refusal()>
  for +sound: {Declared.misrefused(refused, status, inputs) == None{}
    : Maybe<&2, String>}
  Sound(status, inputs, Declared.codes(refused))

def sound_is(status, inputs, refused, sound):
  +statuses = Declared.codes(refused)
  parts(Declared.refusing(statuses),
    Bool.not(Declared.among(status, statuses)),
    Bool.or(Declared.unasked(inputs), Bool.not(Declared.among(422, statuses))),
    Declared.single(statuses), sound)

# each status once, from the four
law single_from:
  for +status: U32
  for +answer: S.Shape
  for +inputs: List<&2, I.Input>
  for +statuses: List<&2, U32>
  for four: Sound(status, inputs, statuses)
  {Shapes.distinct(List.append(&2, String,
    Members.keys(D.answers(status, answer, inputs)), written(statuses)))
    == True{} : Bool}

def single_from(status, answer, inputs, statuses, four):
  match four:
    case (_, other, unclaimed, once):
      answers_once(inputs, status, answer, statuses,
        not_written(status, statuses,
          Bools.not_true(Declared.among(status, statuses), other)),
        written_once(statuses, once), unclaimed)

# the keys of answers with the 415 after them, before some names
law key_more:
  for +answers: List<&2, Object.Member()>
  for +names: List<&2, String>
  {List.append(&2, String,
      Members.keys(List.append(&2, Object.Member(), answers, [D.unlabelled()])),
      names)
    == List.append(&2, String, Members.keys(answers), "415" <> names)
    : List<&2, String>}

# by the answers
def key_more(answers, names):
  match answers:
    case Nil{}:
      {==}
    case Con{Tuple{+name, _}, +more}:
      Equal.cong(List<&2, String>, List<&2, String>, xx => name <> xx,
        List.append(&2, String,
          Members.keys(List.append(&2, Object.Member(), more, [D.unlabelled()])),
          names),
        List.append(&2, String, Members.keys(more), "415" <> names),
        key_more(more, names))

# an own answer of 415 keeps its place when it is told of as one of two
law relabelled_keys:
  for +answer: S.Shape
  for +inputs: List<&2, I.Input>
  {Members.keys(D.relabelled(answer, D.answers(415, answer, inputs)))
    == Members.keys(D.answers(415, answer, inputs)) : List<&2, String>}

# by whether there are inputs
def relabelled_keys(answer, inputs):
  match inputs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# each status once with the 415, whichever way it is told
law labelled_once:
  for +takes: Bool
  for +told: Bool
  for +own: Bool
  for +status: U32
  for +answer: S.Shape
  for +inputs: List<&2, I.Input>
  for +statuses: List<&2, U32>
  for +has_told: {Declared.among(415, statuses) == told : Bool}
  for +is_own: {U32.is_eq(status, 415) == own : Bool}
  for four: Sound(status, inputs, statuses)
  {Shapes.distinct(List.append(&2, String,
    Members.keys(D.labelled(takes, told, own, answer,
      D.answers(status, answer, inputs))), written(statuses)))
    == True{} : Bool}

# a status that is not 415 nor among these is not among them with it
law another:
  for +status: U32
  for +statuses: List<&2, U32>
  for +is_own: {U32.is_eq(status, 415) == False{} : Bool}
  for +other: {Bool.not(Declared.among(status, statuses)) == True{} : Bool}
  {Bool.not(Declared.among(status, 415 <> statuses)) == True{} : Bool}

# by `Status.apart_back`
def another(status, statuses, is_own, other):
  %Equal.sym(Bool, U32.is_eq(415, status), False{},
    Numbers.apart_back(status, 415, is_own)) :
    {Bool.not(Bool.or(_, Declared.among(status, statuses))) == True{} : Bool}
  other

# 415 before statuses that don't have it
law first_once:
  for +statuses: List<&2, U32>
  for +has_told: {Declared.among(415, statuses) == False{} : Bool}
  for +once: {Declared.single(statuses) == True{} : Bool}
  {Declared.single(415 <> statuses) == True{} : Bool}

# by both
def first_once(statuses, has_told, once):
  %Equal.sym(Bool, Declared.among(415, statuses), False{}, has_told) :
    {Bool.and(Bool.not(_), Declared.single(statuses)) == True{} : Bool}
  once

# with a 415 of thalia's beside the others, as one more that is declared
law fresh_once:
  for +status: U32
  for +answer: S.Shape
  for +inputs: List<&2, I.Input>
  for +statuses: List<&2, U32>
  for +has_told: {Declared.among(415, statuses) == False{} : Bool}
  for +is_own: {U32.is_eq(status, 415) == False{} : Bool}
  for four: Sound(status, inputs, statuses)
  {Shapes.distinct(List.append(&2, String,
    Members.keys(List.append(&2, Object.Member(),
      D.answers(status, answer, inputs), [D.unlabelled()])),
    written(statuses))) == True{} : Bool}

# by `single_from` of the statuses with 415 before them
def fresh_once(status, answer, inputs, statuses, has_told, is_own, four):
  match four:
    case (errors, other, unclaimed, once):
      %Equal.sym(List<&2, String>,
        List.append(&2, String, Members.keys(List.append(&2, Object.Member(),
          D.answers(status, answer, inputs), [D.unlabelled()])),
          written(statuses)),
        List.append(&2, String, Members.keys(D.answers(status, answer, inputs)),
          "415" <> written(statuses)),
        key_more(D.answers(status, answer, inputs), written(statuses))) :
        {Shapes.distinct(_) == True{} : Bool}
      single_from(status, answer, inputs, 415 <> statuses,
        (errors, another(status, statuses, is_own, other), unclaimed,
          first_once(statuses, has_told, once)))

# by the three
def labelled_once(
  takes,
  told,
  own,
  status,
  answer,
  inputs,
  statuses,
  has_told,
  is_own,
  four
):
  match takes told own:
    case False{} _ _:
      single_from(status, answer, inputs, statuses, four)
    case True{} True{} _:
      single_from(status, answer, inputs, statuses, four)
    case True{} False{} True{}:
      %Equal.sym(U32, status, 415, Words.equal(status, 415, is_own)) :
        {Shapes.distinct(List.append(&2, String,
          Members.keys(D.relabelled(answer, D.answers(_, answer, inputs))),
          written(statuses))) == True{} : Bool}
      %Equal.sym(List<&2, String>,
        Members.keys(D.relabelled(answer, D.answers(415, answer, inputs))),
        Members.keys(D.answers(415, answer, inputs)),
        relabelled_keys(answer, inputs)) :
        {Shapes.distinct(List.append(&2, String, _, written(statuses)))
          == True{} : Bool}
      %Words.equal(status, 415, is_own) :
        {Shapes.distinct(List.append(&2, String,
          Members.keys(D.answers(_, answer, inputs)), written(statuses)))
          == True{} : Bool}
      single_from(status, answer, inputs, statuses, four)
    case True{} False{} False{}:
      fresh_once(status, answer, inputs, statuses, has_told, is_own, four)

def Laws.statuses_single(status, answer, inputs, refused, sound):
  +statuses = Declared.codes(refused)
  +names = written(statuses)
  +told = D.own(status, answer, inputs, refused)
  %Equal.sym(List<&2, String>,
    Members.keys(List.append(&2, Object.Member(), told,
      Defs.refusals(refused))),
    List.append(&2, String, Members.keys(told), names),
    SchemaFacts.keys_both(told, Defs.refusals(refused), Members.keys(told),
      names, {==}, written_keys(refused))) :
    {Shapes.distinct(_) == True{} : Bool}
  labelled_once(I.body.any(inputs), Declared.among(415, statuses),
    U32.is_eq(status, 415), status, answer, inputs, statuses, {==}, {==},
    sound_is(status, inputs, refused, sound))

# each of a list of statuses of errors is one
law ranged:
  for +code: U32
  for +statuses: List<&2, U32>
  for +errors: {Declared.refusing(statuses) == True{} : Bool}
  for +has: {Declared.among(code, statuses) == True{} : Bool}
  {Bool.and(U32.is_ge(code, 400), U32.is_lt(code, 600)) == True{} : Bool}

# whether the code is the first of them
law ranged_one:
  for +same: Bool
  for +code: U32
  for +one: U32
  for +more: List<&2, U32>
  for +seen: {U32.is_eq(one, code) == same : Bool}
  for +first: {Bool.and(U32.is_ge(one, 400), U32.is_lt(one, 600)) == True{}
    : Bool}
  for +has: {Bool.or(same, Declared.among(code, more)) == True{} : Bool}
  for ih: @+hh: {Declared.among(code, more) == True{} : Bool}
    -> {Bool.and(U32.is_ge(code, 400), U32.is_lt(code, 600)) == True{} : Bool}
  {Bool.and(U32.is_ge(code, 400), U32.is_lt(code, 600)) == True{} : Bool}

def ranged_one(same, code, one, more, seen, first, has, ih):
  match same:
    case True{}:
      %Text.number_equal(one, code, seen) :
        {Bool.and(U32.is_ge(_, 400), U32.is_lt(_, 600)) == True{} : Bool}
      first
    case False{}:
      ih(has)

def ranged(code, statuses, errors, has):
  match statuses:
    case Nil{}:
      Empty.absurd({Bool.and(U32.is_ge(code, 400), U32.is_lt(code, 600))
        == True{} : Bool}, Bools.impossible(has))
    case Con{+one, +more}:
      +first = Bool.and(U32.is_ge(one, 400), U32.is_lt(one, 600))
      ranged_one(U32.is_eq(one, code), code, one, more, {==},
        Bools.left(first, Declared.refusing(more), errors), has,
        hh => ranged(code, more,
          Bools.right(first, Declared.refusing(more), errors), hh))

# a status of a list is none that the list has not
law unlike:
  for +code: U32
  for +status: U32
  for +statuses: List<&2, U32>
  for +none: {Declared.among(status, statuses) == False{} : Bool}
  for +has: {Declared.among(code, statuses) == True{} : Bool}
  {U32.is_eq(code, status) == False{} : Bool}

# whether the code is the first of them
law unlike_one:
  for +same: Bool
  for +code: U32
  for +status: U32
  for +one: U32
  for +more: List<&2, U32>
  for +seen: {U32.is_eq(one, code) == same : Bool}
  for +first: {U32.is_eq(one, status) == False{} : Bool}
  for +has: {Bool.or(same, Declared.among(code, more)) == True{} : Bool}
  for ih: @+hh: {Declared.among(code, more) == True{} : Bool}
    -> {U32.is_eq(code, status) == False{} : Bool}
  {U32.is_eq(code, status) == False{} : Bool}

def unlike_one(same, code, status, one, more, seen, first, has, ih):
  match same:
    case True{}:
      %Text.number_equal(one, code, seen) :
        {U32.is_eq(_, status) == False{} : Bool}
      first
    case False{}:
      ih(has)

def unlike(code, status, statuses, none, has):
  match statuses:
    case Nil{}:
      Empty.absurd({U32.is_eq(code, status) == False{} : Bool},
        Bools.impossible(has))
    case Con{+one, +more}:
      unlike_one(U32.is_eq(one, code), code, status, one, more, {==},
        Bools.neither_left(U32.is_eq(one, status), Declared.among(status, more),
          none), has,
        hh => unlike(code, status, more, Bools.neither_right(
          U32.is_eq(one, status), Declared.among(status, more), none), hh))

# no 422 among them, or no inputs
law unclaimed_one:
  for +inputs: List<&2, I.Input>
  for +code: U32
  for +statuses: List<&2, U32>
  for +unclaimed: {Bool.or(Declared.unasked(inputs),
    Bool.not(Declared.among(422, statuses))) == True{} : Bool}
  for +has: {Declared.among(code, statuses) == True{} : Bool}
  {Bool.or(Declared.unasked(inputs), Bool.not(U32.is_eq(code, 422))) == True{}
    : Bool}

def unclaimed_one(inputs, code, statuses, unclaimed, has):
  match inputs:
    case Nil{}:
      {==}
    case Con{_, _}:
      %Equal.sym(Bool, U32.is_eq(code, 422), False{}, unlike(code, 422,
        statuses, Bools.not_true(Declared.among(422, statuses), unclaimed),
        has)) :
        {Bool.not(_) == True{} : Bool}
      {==}

# the three of one of them, from the four
law right_from:
  for +status: U32
  for +inputs: List<&2, I.Input>
  for +statuses: List<&2, U32>
  for +code: U32
  for +has: {Declared.among(code, statuses) == True{} : Bool}
  for four: Sound(status, inputs, statuses)
  ({Bool.and(U32.is_ge(code, 400), U32.is_lt(code, 600)) == True{} : Bool}
    & {U32.is_eq(code, status) == False{} : Bool}
    & {Bool.or(Declared.unasked(inputs), Bool.not(U32.is_eq(code, 422)))
      == True{} : Bool})

def right_from(status, inputs, statuses, code, has, four):
  match four:
    case (errors, other, unclaimed, _):
      (ranged(code, statuses, errors, has),
        unlike(code, status, statuses,
          Bools.not_true(Declared.among(status, statuses), other), has),
        unclaimed_one(inputs, code, statuses, unclaimed, has))

def Laws.refusals_right(status, inputs, refused, code, has, sound):
  right_from(status, inputs, Declared.codes(refused), code, has,
    sound_is(status, inputs, refused, sound))

# either or true is true
law or_true:
  for +one: Bool
  {Bool.or(one, True{}) == True{} : Bool}

def or_true(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.right_compiles(status, inputs, code, _says, ge, lt, other, free):
  %Equal.sym(Bool, U32.is_ge(code, 400), True{}, ge) :
    {Declared.misrefused.on(Bool.and(Bool.and(_, U32.is_lt(code, 600)), True{}),
      Bool.not(Bool.or(U32.is_eq(code, status), False{})),
      Bool.or(Declared.unasked(inputs),
        Bool.not(Bool.or(U32.is_eq(code, 422), False{}))), True{}) == None{}
      : Maybe<&2, String>}
  %Equal.sym(Bool, U32.is_lt(code, 600), True{}, lt) :
    {Declared.misrefused.on(Bool.and(Bool.and(True{}, _), True{}),
      Bool.not(Bool.or(U32.is_eq(code, status), False{})),
      Bool.or(Declared.unasked(inputs),
        Bool.not(Bool.or(U32.is_eq(code, 422), False{}))), True{}) == None{}
      : Maybe<&2, String>}
  %Equal.sym(Bool, U32.is_eq(code, status), False{}, other) :
    {Declared.misrefused.on(True{}, Bool.not(Bool.or(_, False{})),
      Bool.or(Declared.unasked(inputs),
        Bool.not(Bool.or(U32.is_eq(code, 422), False{}))), True{}) == None{}
      : Maybe<&2, String>}
  %Equal.sym(Bool, U32.is_eq(code, 422), False{}, free) :
    {Declared.misrefused.on(True{}, True{},
      Bool.or(Declared.unasked(inputs), Bool.not(Bool.or(_, False{}))), True{})
      == None{} : Maybe<&2, String>}
  %Equal.sym(Bool, Bool.or(Declared.unasked(inputs), True{}), True{},
    or_true(Declared.unasked(inputs))) :
    {Declared.misrefused.on(True{}, True{}, _, True{}) == None{}
      : Maybe<&2, String>}
  {==}

def Laws.declared_type(
  _refused,
  _sends,
  _tag,
  _verb,
  _path,
  _id,
  _says,
  _inputs,
  _status,
  _answer,
  _had,
  _run
):
  {==}
