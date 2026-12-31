# proofs of laws/RepeatedNamesRefused.bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/check.bend as Check
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/declared.bend as Declared
import ../laws/RepeatedNamesRefused.bend as Laws
import ../src/input.bend as I
import ./lemmas/WalkedGiven.bend as Walked
import ./lemmas/Flattened.bend as Flattened
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/flat.bend as Flat
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/facts/flat.bend as FlatFacts
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/facts/bools.bend as Bools
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/facts/text.bend as Text

# nothing after a list
law append_nil:
  for +errors: List<&2, Value.Json>
  {List.append(&2, Value.Json, errors, Nil{}) == errors : List<&2, Value.Json>}

# by induction on errors
def append_nil(errors):
  match errors:
    case Nil{}:
      {==}
    case Con{+one, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, x => one <> x,
        List.append(&2, Value.Json, more, Nil{}), more, append_nil(more))

# lists after one another, however they are taken together
law append_assoc:
  for +one: List<&2, Value.Json>
  for +two: List<&2, Value.Json>
  for +three: List<&2, Value.Json>
  {List.append(&2, Value.Json, one, List.append(&2, Value.Json, two, three))
    == List.append(&2, Value.Json, List.append(&2, Value.Json, one, two), three)
    : List<&2, Value.Json>}

# by induction on one
def append_assoc(one, two, three):
  match one:
    case Nil{}:
      {==}
    case Con{+first, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, x => first <> x,
        List.append(&2, Value.Json, more,
          List.append(&2, Value.Json, two, three)),
        List.append(&2, Value.Json, List.append(&2, Value.Json, more, two),
          three), append_assoc(more, two, three))

# what was read with errors after it is told those, after its own
law before_told:
  for -A: Data
  for +got: Check.Read<A>
  for +extra: List<&2, Value.Json>
  for +told: List<&2, Value.Json>
  {Check.errors.of(A, I.before(A, got,
      List.append(&2, Value.Json, extra, told)))
    == List.append(&2, Value.Json,
      List.append(&2, Value.Json, Check.errors.of(A, got), extra), told)
    : List<&2, Value.Json>}

# by the cases of got and the lists, with append_nil and append_assoc
def before_told(A, got, extra, told):
  match got extra told:
    case Check.Good{_} Nil{} Nil{}:
      {==}
    case Check.Good{_} Nil{} Con{_, _}:
      {==}
    case Check.Good{_} Con{_, _} _:
      {==}
    case Check.Wrong{+more} Nil{} Nil{}:
      %Equal.sym(List<&2, Value.Json>,
          List.append(&2, Value.Json, more, Nil{}), more, append_nil(more)) :
        {more == List.append(&2, Value.Json, _, Nil{})
          : List<&2, Value.Json>}
      Equal.sym(List<&2, Value.Json>,
        List.append(&2, Value.Json, more, Nil{}), more, append_nil(more))
    case Check.Wrong{+more} Nil{} Con{+x, +xs}:
      %Equal.sym(List<&2, Value.Json>, Flat.append(Value.Json, more, x <> xs),
          List.append(&2, Value.Json, more, x <> xs), FlatFacts.append_same(Value.Json, more, x <> xs)) :
        {_ == List.append(&2, Value.Json, List.append(&2, Value.Json, more, Nil{}), x <> xs) : List<&2, Value.Json>}
      append_assoc(more, Nil{}, x <> xs)
    case Check.Wrong{+more} Con{+x, +xs} +told:
      +all = {x <> List.append(&2, Value.Json, xs, told) : List<&2, Value.Json>}
      %Equal.sym(List<&2, Value.Json>, Flat.append(Value.Json, more, all),
          List.append(&2, Value.Json, more, all), FlatFacts.append_same(Value.Json, more, all)) :
        {_ == List.append(&2, Value.Json, List.append(&2, Value.Json, more, x <> xs), told) : List<&2, Value.Json>}
      append_assoc(more, x <> xs, told)

def Laws.repeats_told(inputs, path, query, headers, body, known):
  +got = {I.gather(inputs, I.Asked{path, query, headers, Some{body}})
    : Check.Read<I.Given(inputs)>}
  +both = {List.append(&2, Value.Json, I.strays(body, known), I.doubled(body, known)) : List<&2, Value.Json>}
  +before = {List.append(&2, Value.Json, Check.errors.of(I.Given(inputs), got), I.strays(body, known))
    : List<&2, Value.Json>}
  %Equal.sym(List<&2, Value.Json>, I.beyond(body, known), both, Flattened.beyond_same(body, known)) :
    Sigma<&2, &2, List<&2, Value.Json>, earlier =>
      {Check.errors.of(I.Given(inputs), I.before(I.Given(inputs), got, _))
        == List.append(&2, Value.Json, earlier, I.doubled(body, known)) : List<&2, Value.Json>}>
  (before,
    before_told(I.Given(inputs), got, I.strays(body, known),
      I.doubled(body, known)))

# whether a list has nothing
def silent(errors: List<&2, Value.Json>) -> Type:
  match errors:
    case Nil{}:
      Unit
    case Con{_, _}:
      Empty

# nothing is not something
law differ:
  for +one: Value.Json
  for +more: List<&2, Value.Json>
  for +hh: {Nil{} == one <> more : List<&2, Value.Json>}
  Empty

# by what each of them is
def differ(one, more, hh):
  %hh : silent(_)
  Unit{}

# a list that nothing is after is nothing only when that is
law after_nothing:
  for +before: List<&2, Value.Json>
  for +told: List<&2, Value.Json>
  for +hh: {Nil{} == List.append(&2, Value.Json, before, told)
    : List<&2, Value.Json>}
  {told == Nil{} : List<&2, Value.Json>}

# by the cases of before
def after_nothing(before, told, hh):
  match before:
    case Nil{}:
      Equal.sym(List<&2, Value.Json>, Nil{}, told, hh)
    case Con{+x, +xs}:
      Empty.absurd({told == Nil{} : List<&2, Value.Json>},
        differ(x, List.append(&2, Value.Json, xs, told), hh))

# that nothing was told of, once what is told is taken apart
law none_told:
  for +told: List<&2, Value.Json>
  for ih: Sigma<&2, &2, List<&2, Value.Json>, before =>
    {Nil{} == List.append(&2, Value.Json, before, told)
      : List<&2, Value.Json>}>
  {told == Nil{} : List<&2, Value.Json>}

# by after_nothing
def none_told(told, ih):
  match ih:
    case Tuple{+before, +hh}:
      after_nothing(before, told, hh)

# what was read is told nothing
law nothing_of:
  for +inputs: List<&2, I.Input>
  for +taken: Check.Read<I.Given(inputs)>
  for +values: I.Given(inputs)
  for +told: List<&2, Value.Json>
  for +read: {taken == Check.Good{values} : Check.Read<I.Given(inputs)>}
  for ih: Sigma<&2, &2, List<&2, Value.Json>, before =>
    {Check.errors.of(I.Given(inputs), taken)
      == List.append(&2, Value.Json, before, told) : List<&2, Value.Json>}>
  Sigma<&2, &2, List<&2, Value.Json>, before =>
    {Nil{} == List.append(&2, Value.Json, before, told)
      : List<&2, Value.Json>}>

# by rewriting what was taken
def nothing_of(inputs, taken, values, told, read, ih):
  match ih:
    case Tuple{+before, +hh}:
      (before, Equal.trans(List<&2, Value.Json>, Nil{},
        Check.errors.of(I.Given(inputs), taken),
        List.append(&2, Value.Json, before, told),
        Equal.sym(List<&2, Value.Json>,
          Check.errors.of(I.Given(inputs), taken), Nil{},
          Equal.cong(Check.Read<I.Given(inputs)>, List<&2, Value.Json>,
            x => Check.errors.of(I.Given(inputs), x), taken,
            Check.Good{values}, read)), hh))

def Laws.none_read(
  inputs,
  path,
  query,
  headers,
  octets,
  body,
  values,
  parsed,
  good
):
  +known = {I.names(I.Body{}, inputs) : List<&2, String>}
  +taken = {I.take(inputs, path, query, headers, Check.Good{body}, known)
    : Check.Read<I.Given(inputs)>}
  +read = {Equal.trans(Check.Read<I.Given(inputs)>, taken,
      I.given.tree(inputs, path, query, headers, octets), Check.Good{values},
      Equal.cong(Check.Read<Value.Json>, Check.Read<I.Given(inputs)>,
        x => I.take(inputs, path, query, headers, x, known), Check.Good{body},
        I.body.for(known, octets),
        Equal.sym(Check.Read<Value.Json>, I.body.for(known, octets),
          Check.Good{body}, parsed)),
      Equal.trans(Check.Read<I.Given(inputs)>, I.given.tree(inputs, path, query, headers, octets),
        I.given(inputs, path, query, headers, octets), Check.Good{values},
        Equal.sym(Check.Read<I.Given(inputs)>, I.given(inputs, path, query, headers, octets),
          I.given.tree(inputs, path, query, headers, octets),
          Walked.given_same(inputs, path, query, headers, octets)), good))
    : {taken == Check.Good{values} : Check.Read<I.Given(inputs)>}}
  none_told(I.doubled(body, known),
    nothing_of(inputs, taken, values,
      I.doubled(body, known), read,
      Laws.repeats_told(inputs, path, query, headers, body, known)))

def Laws.once_as_before(inputs, path, query, headers, body, known, once):
  %Equal.sym(List<&2, Value.Json>, I.beyond(body, known),
      List.append(&2, Value.Json, I.strays(body, known), I.doubled(body, known)),
      Flattened.beyond_same(body, known)) :
    {I.before(I.Given(inputs), I.gather(inputs, I.Asked{path, query, headers, Some{body}}), _)
      == I.before(I.Given(inputs), I.gather(inputs,
        I.Asked{path, query, headers, Some{body}}), I.strays(body, known))
      : Check.Read<I.Given(inputs)>}
  %Equal.sym(List<&2, Value.Json>, I.doubled(body, known),
      Nil{}, once) :
    {I.before(I.Given(inputs), I.gather(inputs,
        I.Asked{path, query, headers, Some{body}}),
        List.append(&2, Value.Json, I.strays(body, known), _))
      == I.before(I.Given(inputs), I.gather(inputs,
        I.Asked{path, query, headers, Some{body}}), I.strays(body, known))
      : Check.Read<I.Given(inputs)>}
  Equal.cong(List<&2, Value.Json>, Check.Read<I.Given(inputs)>,
    x => I.before(I.Given(inputs), I.gather(inputs,
      I.Asked{path, query, headers, Some{body}}), x),
    List.append(&2, Value.Json, I.strays(body, known), Nil{}),
    I.strays(body, known), append_nil(I.strays(body, known)))

# a name that is one of these is among those told of, once it is named whether it
# is the first
law each_told.at:
  for +same: Bool
  for +body: Value.Json
  for +next: String
  for +more: List<&2, String>
  for +name: String
  for +as_same: {String.eq(name, next) == same : Bool}
  for +one: {Bool.or(same, Declared.has(name, more))
    == True{} : Bool}
  for +good: {I.doubled(body, next <> more) == Nil{} : List<&2, Value.Json>}
  for ih: @c: {Declared.has(name, more) == True{} : Bool}
    -> @g: {I.doubled(body, more) == Nil{} : List<&2, Value.Json>} ->
    {Check.repeated([Value.JStr{name}, Value.JStr{"body"}], body, name) == Nil{}
      : List<&2, Value.Json>}
  {Check.repeated([Value.JStr{name}, Value.JStr{"body"}], body, name) == Nil{}
    : List<&2, Value.Json>}

# the first of two lists that are nothing together is nothing
law nothing_first:
  for +one: List<&2, Value.Json>
  for +two: List<&2, Value.Json>
  for +hh: {List.append(&2, Value.Json, one, two) == Nil{}
    : List<&2, Value.Json>}
  {one == Nil{} : List<&2, Value.Json>}

# by the cases of one
def nothing_first(one, two, hh):
  match one:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      Empty.absurd({x <> xs == Nil{} : List<&2, Value.Json>},
        differ(x, List.append(&2, Value.Json, xs, two),
          Equal.sym(List<&2, Value.Json>,
            x <> List.append(&2, Value.Json, xs, two), Nil{}, hh)))

# and so is the second
law nothing_second:
  for +one: List<&2, Value.Json>
  for +two: List<&2, Value.Json>
  for +hh: {List.append(&2, Value.Json, one, two) == Nil{}
    : List<&2, Value.Json>}
  {two == Nil{} : List<&2, Value.Json>}

# by the cases of one
def nothing_second(one, two, hh):
  match one:
    case Nil{}:
      hh
    case Con{+x, +xs}:
      Empty.absurd({two == Nil{} : List<&2, Value.Json>},
        differ(x, List.append(&2, Value.Json, xs, two),
          Equal.sym(List<&2, Value.Json>,
            x <> List.append(&2, Value.Json, xs, two), Nil{}, hh)))

# by the cases of same, with Text.text_equal
def each_told.at(same, body, next, more, name, as_same, one, good, ih):
  match same:
    case True{}:
      %Equal.sym(String, name, next, Text.text_equal(name, next, as_same)) :
        {Check.repeated([Value.JStr{_}, Value.JStr{"body"}], body, _) == Nil{}
          : List<&2, Value.Json>}
      nothing_first(
        Check.repeated([Value.JStr{next}, Value.JStr{"body"}], body, next),
        I.doubled(body, more), good)
    case False{}:
      ih(one, nothing_second(
        Check.repeated([Value.JStr{next}, Value.JStr{"body"}], body, next),
        I.doubled(body, more), good))

def Laws.each_told(body, known, name, one, good):
  match known:
    case Nil{}:
      Empty.absurd({Check.repeated([Value.JStr{name}, Value.JStr{"body"}], body,
        name) == Nil{} : List<&2, Value.Json>}, Bools.impossible(one))
    case Con{+next, +more}:
      each_told.at(String.eq(name, next), body, next, more, name, {==}, one,
        good, c => g => Laws.each_told(body, more, name, c, g))
