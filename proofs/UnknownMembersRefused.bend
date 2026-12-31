# proofs of laws/UnknownMembersRefused.bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x378b2040883422522511f5be27114c6b/src/check.bend as Check
import 0x378b2040883422522511f5be27114c6b/src/facts/bools.bend as Bools
import 0x378b2040883422522511f5be27114c6b/src/facts/defs/reads.bend as Reads
import ../laws/UnknownMembersRefused.bend as Laws
import ../laws/defs/Bodies.bend as Defs
import ../src/input.bend as I
import ../src/unicode.bend as U
import ezjson@1.15.0.0/src/octets.bend as Octets
import ezjson@1.15.0.0/src/facts/octets/held.bend as Held
import ./lemmas/Parsed.bend as Parsed
import ./lemmas/WalkedGiven.bend as Walked
import ./lemmas/Flattened.bend as Flattened

def Laws.unknown_told(key, value, more, known, other):
  %Equal.sym(Bool, List.contains(~String, ~String.eq, known, key), False{},
    other) : {I.with(Value.Json, Bool.not(_), I.stray(key, value),
      I.strays(more, known)) == I.stray(key, value) <> I.strays(more, known)
      : List<&2, Value.Json>}
  {==}

# a member that is told of nothing has one of the names
law member_known:
  for +has: Bool
  for -stray: Value.Json
  for -more: List<&2, Value.Json>
  for -others: Bool
  for +none: {Reads.told(I.with(Value.Json, Bool.not(has), stray, more))
    == False{} : Bool}
  for ih: @+hh: {Reads.told(more) == False{} : Bool}
    -> {others == True{} : Bool}
  {Bool.and(has, others) == True{} : Bool}

def member_known(has, stray, more, others, none, ih):
  match has:
    case True{}:
      ih(none)
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, Bools.absurd(none))

# when nothing is told, all members have one of the names
law none_told:
  for +body: Value.Json
  for +known: List<&2, String>
  for +none: {Reads.told(I.strays(body, known)) == False{} : Bool}
  {Defs.all_known(body, known) == True{} : Bool}

def none_told(body, known, none):
  match body:
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JObj{+members}:
      none_told(members, known, none)
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{+key, +value, +more}:
      member_known(List.contains(~String, ~String.eq, known, key),
        I.stray(key, value), I.strays(more, known), Defs.all_known(more, known),
        none, hh => none_told(more, known, hh))
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{+src, +nn, +value, +more}:
      +key = {Value.span.text(src, nn) : String}
      member_known(List.contains(~String, ~String.eq, known, key),
        I.stray(key, value), I.strays(more, known), Defs.all_known(more, known),
        none, hh => none_told(more, known, hh))

# whether something was read
def is_good(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      True{}
    case Check.Wrong{_}:
      False{}

# what was read has nothing told after it
law before_none:
  for -A: Data
  for +got: Check.Read<A>
  for +errors: List<&2, Value.Json>
  for +good: {is_good(A, I.before(A, got, errors)) == True{} : Bool}
  {Reads.told(errors) == False{} : Bool}

def before_none(A, got, errors, good):
  match got errors:
    case _ Nil{}:
      {==}
    case Check.Good{_} Con{_, _}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(good))
    case Check.Wrong{_} Con{_, _}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(good))

# when two lists together tell nothing, the first tells nothing
law first_silent:
  for +one: List<&2, Value.Json>
  for +two: List<&2, Value.Json>
  for +none: {Reads.told(List.append(&2, Value.Json, one, two)) == False{}
    : Bool}
  {Reads.told(one) == False{} : Bool}

def first_silent(one, two, none):
  match one:
    case Nil{}:
      {==}
    case Con{_, _}:
      Empty.absurd({True{} == False{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, none)))

# nothing was read when something was told before it
law after_wrong:
  for -A: Data
  for +error: Value.Json
  for +errors: List<&2, Value.Json>
  for +got: Check.Read<A>
  {is_good(A, Check.after(A, error <> errors, got)) == False{} : Bool}

def after_wrong(A, error, errors, got):
  match got:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

# the inputs of a body that was read with nothing wrong with it
law take_known:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Value.Json
  for +known: List<&2, String>
  for +wrong: List<&2, Value.Json>
  for +good: {is_good(I.Given(inputs), I.take(inputs, path, query, headers,
    Check.after(Value.Json, wrong, Check.Good{body}), known)) == True{} : Bool}
  {Defs.all_known(body, known) == True{} : Bool}

def take_known(inputs, path, query, headers, body, known, wrong, good):
  match wrong:
    case Nil{}:
      +all = {List.append(&2, Value.Json, I.strays(body, known), I.doubled(body, known)) : List<&2, Value.Json>}
      +got = {I.gather(inputs, I.Asked{path, query, headers, Some{body}}) : Check.Read<I.Given(inputs)>}
      +read = {Equal.trans(Bool, is_good(I.Given(inputs), I.before(I.Given(inputs), got, all)),
          is_good(I.Given(inputs), I.before(I.Given(inputs), got, I.beyond(body, known))), True{},
          Equal.cong(List<&2, Value.Json>, Bool, x => is_good(I.Given(inputs), I.before(I.Given(inputs), got, x)),
            all, I.beyond(body, known),
            Equal.sym(List<&2, Value.Json>, I.beyond(body, known), all, Flattened.beyond_same(body, known))),
          good) : {is_good(I.Given(inputs), I.before(I.Given(inputs), got, all)) == True{} : Bool}}
      none_told(body, known, first_silent(I.strays(body, known),
        I.doubled(body, known), before_none(I.Given(inputs), got, all, read)))
    case Con{+error, +errors}:
      Empty.absurd({Defs.all_known(body, known) == True{} : Bool},
        Bools.impossible(Equal.trans(Bool, False{}, is_good(I.Given(inputs),
          Check.after(I.Given(inputs), error <> errors,
            I.gather(inputs, I.Asked{path, query, headers, None{}}))), True{},
          Equal.sym(Bool, is_good(I.Given(inputs),
            Check.after(I.Given(inputs), error <> errors,
              I.gather(inputs, I.Asked{path, query, headers, None{}}))), False{},
            after_wrong(I.Given(inputs), error, errors,
              I.gather(inputs, I.Asked{path, query, headers, None{}}))), good)))

# the inputs of a body that is JSON
law body_known:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +way: List<&2, Value.Json>
  for +is_empty: Bool
  for +body: Value.Json
  for +known: List<&2, String>
  for +good: {is_good(I.Given(inputs), I.take(inputs, path, query, headers,
    I.body.at(way, is_empty, Some{body}), known)) == True{} : Bool}
  {Defs.all_known(body, known) == True{} : Bool}

def body_known(inputs, path, query, headers, way, is_empty, body, known, good):
  match is_empty:
    case True{}:
      +error = {Check.missing(way, Json.null()) : Value.Json}
      Empty.absurd({Defs.all_known(body, known) == True{} : Bool},
        Bools.impossible(Equal.trans(Bool, False{}, is_good(I.Given(inputs),
          Check.after(I.Given(inputs), [error],
            I.gather(inputs, I.Asked{path, query, headers, None{}}))), True{},
          Equal.sym(Bool, is_good(I.Given(inputs),
            Check.after(I.Given(inputs), [error],
              I.gather(inputs, I.Asked{path, query, headers, None{}}))), False{},
            after_wrong(I.Given(inputs), error, Nil{},
              I.gather(inputs, I.Asked{path, query, headers, None{}}))), good)))
    case False{}:
      take_known(inputs, path, query, headers, body, known,
        Check.not.record(Check.At{way, body}), good)

# of a body whose words some tree says
def none_of_tree(
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  +tree: Held.Tree,
  +body: Value.Json,
  +values: I.Given(inputs),
  +name: String,
  +names: List<&2, String>,
  +some: {I.names(I.Body{}, inputs) == name <> names : List<&2, String>},
  +said: {U.holds(Octets.octets(len, Held.held(tree))) == True{} : Bool},
  +parsed: {Json.parse_octets(len, Held.held(tree)) == Some{body} : Maybe<&2, Value.Json>}
) -> ({I.given(inputs, path, query, headers, Bytes.Bytes{len, Held.held(tree)})
    == Check.Good{values} : Check.Read<I.Given(inputs)>}
  -> {Defs.all_known(body, I.names(I.Body{}, inputs)) == True{} : Bool}):
  good =>
    +known = {I.names(I.Body{}, inputs) : List<&2, String>}
    +way = {[Json.str("body")] : List<&2, Value.Json>}
    +read = Equal.trans(Check.Read<Value.Json>, I.body.for(known, Bytes.Bytes{len, Held.held(tree)}),
      I.body.at(way, U32.is_zero(len), I.body.parsed(len, U.scan(len, Held.held(tree)))),
        I.body.at(way, U32.is_zero(len), Some{body}),
      Equal.cong(List<&2, String>, Check.Read<Value.Json>,
        xx => I.body.for(xx, Bytes.Bytes{len, Held.held(tree)}), known, name <> names, some),
      Equal.cong(Maybe<&2, Value.Json>, Check.Read<Value.Json>,
        xx => I.body.at(way, U32.is_zero(len), xx), I.body.parsed(len, U.scan(len, Held.held(tree))), Some{body},
        Parsed.clean(len, Held.held(tree), Some{body}, said, parsed)))
    body_known(inputs, path, query, headers, way, U32.is_zero(len), body, known,
      Equal.trans(Bool, is_good(I.Given(inputs), I.take(inputs, path, query, headers,
          I.body.at(way, U32.is_zero(len), Some{body}), known)),
        is_good(I.Given(inputs), I.take(inputs, path, query, headers,
          I.body.for(known, Bytes.Bytes{len, Held.held(tree)}), known)), True{},
        Equal.cong(Check.Read<Value.Json>, Bool,
          xx => is_good(I.Given(inputs), I.take(inputs, path, query, headers, xx, known)),
          I.body.at(way, U32.is_zero(len), Some{body}), I.body.for(known, Bytes.Bytes{len, Held.held(tree)}),
          Equal.sym(Check.Read<Value.Json>, I.body.for(known, Bytes.Bytes{len, Held.held(tree)}),
            I.body.at(way, U32.is_zero(len), Some{body}), read)),
        Equal.cong(Check.Read<I.Given(inputs)>, Bool,
          xx => is_good(I.Given(inputs), xx), I.given.tree(inputs, path, query, headers,
            Bytes.Bytes{len, Held.held(tree)}),
          Check.Good{values},
          Equal.trans(Check.Read<I.Given(inputs)>, I.given.tree(inputs, path, query, headers,
            Bytes.Bytes{len, Held.held(tree)}),
            I.given(inputs, path, query, headers, Bytes.Bytes{len, Held.held(tree)}), Check.Good{values},
            Equal.sym(Check.Read<I.Given(inputs)>, I.given(inputs, path, query, headers,
              Bytes.Bytes{len, Held.held(tree)}),
              I.given.tree(inputs, path, query, headers, Bytes.Bytes{len, Held.held(tree)}),
              Walked.given_same(inputs, path, query, headers, Bytes.Bytes{len, Held.held(tree)})), good))))

# and of any array
def none_of_array(
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  -words: Array<U32>,
  found: Held.Held(words),
  +body: Value.Json,
  +values: I.Given(inputs),
  +name: String,
  +names: List<&2, String>,
  +some: {I.names(I.Body{}, inputs) == name <> names : List<&2, String>}
) -> ({U.holds(Octets.octets(len, words)) == True{} : Bool}
    -> {Json.parse_octets(len, words) == Some{body} : Maybe<&2, Value.Json>}
    -> {I.given(inputs, path, query, headers, Bytes.Bytes{len, words})
      == Check.Good{values} : Check.Read<I.Given(inputs)>}
    -> {Defs.all_known(body, I.names(I.Body{}, inputs)) == True{} : Bool}):
  (+tree, same) = found
  %same : ({U.holds(Octets.octets(len, _)) == True{} : Bool}
    -> {Json.parse_octets(len, _) == Some{body} : Maybe<&2, Value.Json>}
    -> {I.given(inputs, path, query, headers, Bytes.Bytes{len, _})
      == Check.Good{values} : Check.Read<I.Given(inputs)>}
    -> {Defs.all_known(body, I.names(I.Body{}, inputs)) == True{} : Bool})
  said => parsed => good =>
    none_of_tree(inputs, path, query, headers, len, tree, body, values, name, names, some, said, parsed)(good)

def Laws.none_unknown(
  inputs,
  path,
  query,
  headers,
  len,
  words,
  body,
  values,
  name,
  names,
  some,
  said,
  parsed,
  good
):
  none_of_array(inputs, path, query, headers, len, words, Held.is_held(words), body, values, name, names,
    some)(said)(parsed)(good)
