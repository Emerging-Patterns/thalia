# proofs of laws/DocumentTellsTheAnswers.bend
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ../laws/DocumentTellsTheAnswers.bend as Laws
import ../laws/defs/Documents.bend as Defs
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/input.bend as I
import ../src/document.bend as D
import ../src/declared.bend as Declared
import ./lemmas/Bools.bend as Bools
import ./lemmas/Objects.bend as Objects
import ./lemmas/Operations.bend as Operations
import ./lemmas/Text.bend as Text

# the answers are the last members of an operation
law first_responses:
  for +id: String
  for +has: Bool
  for +says: String
  for +params: List<&2, Value.Json>
  for +fields: List<&2, S.Field>
  for +responses: Value.Json
  {Defs.first_of(Operations.members(id, has, says, params, fields, responses),
    "responses") == Some{responses} : Maybe<&2, Value.Json>}

def first_responses(id, has, says, params, fields, responses):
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
  +responses = D.object(D.answers(status, answer, inputs))
  +all = Operations.members(id, has, says, D.parameters(inputs),
    D.bodies(inputs), responses)
  Equal.trans(Maybe<&2, Value.Json>, Check.member(D.object(all), "responses"),
    Defs.first_of(all, "responses"), Some{responses},
    Objects.object_first(all, "responses"),
    first_responses(id, has, says, D.parameters(inputs), D.bodies(inputs),
      responses))

def Laws.status_told(_status, _answer):
  {==}

def Laws.refusal_told(_status, _answer, _input, _more):
  {==}

def Laws.components_there(_title, _version, _docs):
  {==}

# --- names ---

# the names of some members
def keys(members: List<&2, D.Member()>) -> List<&2, String>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(name, _), more}:
      name <> keys(more)

# those of members after others
law keys_after:
  for +one: List<&2, D.Member()>
  for +two: List<&2, D.Member()>
  {keys(List.append(&2, D.Member(), one, two))
    == List.append(&2, String, keys(one), keys(two)) : List<&2, String>}

def keys_after(one, two):
  match one:
    case Nil{}:
      {==}
    case Con{Tuple{+name, +value}, +more}:
      Equal.cong(List<&2, String>, List<&2, String>, xx => name <> xx,
        keys(List.append(&2, D.Member(), more, two)),
        List.append(&2, String, keys(more), keys(two)), keys_after(more, two))

# those of members after others, in the words of a law
law keys_both:
  for +one: List<&2, D.Member()>
  for +two: List<&2, D.Member()>
  for +first: List<&2, String>
  for +second: List<&2, String>
  for +h1: {keys(one) == first : List<&2, String>}
  for +h2: {keys(two) == second : List<&2, String>}
  {keys(List.append(&2, D.Member(), one, two))
    == List.append(&2, String, first, second) : List<&2, String>}

def keys_both(one, two, first, second, h1, h2):
  %h1 : {keys(List.append(&2, D.Member(), one, two))
    == List.append(&2, String, _, second) : List<&2, String>}
  %h2 : {keys(List.append(&2, D.Member(), one, two))
    == List.append(&2, String, keys(one), _) : List<&2, String>}
  keys_after(one, two)

# the shapes by name in a shape have its names
law named_keys:
  for +shape: S.Shape
  {keys(D.named(shape)) == Defs.names_in(shape) : List<&2, String>}

def named_keys(shape):
  match shape:
    case S.Many{+of}:
      named_keys(of)
    case S.Opt{+of}:
      named_keys(of)
    case S.Named{+name, +of}:
      Equal.cong(List<&2, String>, List<&2, String>, xx => name <> xx,
        keys(D.named(of)), Defs.names_in(of), named_keys(of))
    case S.Row{_, _, _, +of, +rest}:
      keys_both(D.named(of), D.named(rest), Defs.names_in(of),
        Defs.names_in(rest), named_keys(of), named_keys(rest))
    case S.Str{}:
      {==}
    case S.One{_}:
      {==}
    case S.Whole{_, _}:
      {==}
    case S.Signed{_, _}:
      {==}
    case S.Dec{}:
      {==}
    case S.Flag{}:
      {==}
    case S.Obj{}:
      {==}
    case S.Any{}:
      {==}
    case S.End{}:
      {==}

# so have those of some inputs
law inputs_keys:
  for +inputs: List<&2, I.Input>
  {keys(D.inputs.named(inputs)) == Defs.names_put_in(inputs)
    : List<&2, String>}

def inputs_keys(inputs):
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{_, S.Field{_, _, _, +shape}}, +more}:
      keys_both(D.named(shape), D.inputs.named(more), Defs.names_in(shape),
        Defs.names_put_in(more), named_keys(shape), inputs_keys(more))

# nothing after a list leaves it
law append_none:
  for +members: List<&2, D.Member()>
  {List.append(&2, D.Member(), members, Nil{}) == members
    : List<&2, D.Member()>}

def append_none(members):
  match members:
    case Nil{}:
      {==}
    case Con{+member, +more}:
      Equal.cong(List<&2, D.Member()>, List<&2, D.Member()>,
        xx => member <> xx, List.append(&2, D.Member(), more, Nil{}), more,
        append_none(more))

# and those of some routes
law components_keys:
  for +docs: List<&2, D.Doc>
  {keys(D.components(docs)) == Defs.names_of(docs) : List<&2, String>}

def components_keys(docs):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{_, _, _, _, +inputs, _, +answer}, +more}:
      %Equal.sym(List<&2, D.Member()>,
        List.append(&2, D.Member(), D.components(more), Nil{}),
        D.components(more), append_none(D.components(more))) :
        {keys(List.append(&2, D.Member(), D.named(answer),
          List.append(&2, D.Member(), D.inputs.named(inputs), _)))
          == Defs.names_of(D.Doc{"", "", "", "", inputs, 0, answer} <> more)
          : List<&2, String>}
      keys_both(D.named(answer),
        List.append(&2, D.Member(), D.inputs.named(inputs), D.components(more)),
        Defs.names_in(answer),
        List.append(&2, String, Defs.names_put_in(inputs), Defs.names_of(more)),
        named_keys(answer),
        keys_both(D.inputs.named(inputs), D.components(more),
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
  for +members: List<&2, D.Member()>
  for +name: String
  for +has: {Declared.has(name, keys(members)) == True{} : Bool}
  {Maybe.is_some(&2, Value.Json, Defs.first_of(members, name)) == True{}
    : Bool}

def first_there(members, name, has):
  match members:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(has))
    case Con{Tuple{+other, +value}, +more}:
      one_there(String.eq(other, name), value, Defs.first_of(more, name),
        Declared.has(name, keys(more)),
        Equal.trans(Bool,
          Bool.or(String.eq(other, name), Declared.has(name, keys(more))),
          Bool.or(String.eq(name, other), Declared.has(name, keys(more))),
          True{}, Equal.cong(Bool, Bool,
            xx => Bool.or(xx, Declared.has(name, keys(more))),
            String.eq(other, name), String.eq(name, other),
            Text.same_back(other, name)), has),
        hh => first_there(more, name, hh))

def Laws.names_there(docs, name, has):
  %Equal.sym(Maybe<&2, Value.Json>,
    Check.member(D.object(D.components(docs)), name),
    Defs.first_of(D.components(docs), name),
    Objects.object_first(D.components(docs), name)) :
    {Maybe.is_some(&2, Value.Json, _) == True{} : Bool}
  first_there(D.components(docs), name, Equal.trans(Bool,
    Declared.has(name, keys(D.components(docs))),
    Declared.has(name, Defs.names_of(docs)), True{},
    Equal.cong(List<&2, String>, Bool, xx => Declared.has(name, xx),
      keys(D.components(docs)), Defs.names_of(docs), components_keys(docs)),
    has))
