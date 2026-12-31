# proofs of laws/NeedsComeFirst.bend
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import 0x378b2040883422522511f5be27114c6b/src/facts/bools.bend as Bools
import 0x378b2040883422522511f5be27114c6b/main.bend as E
import 0x378b2040883422522511f5be27114c6b/src/shape.bend as S
import ezjson@1.15.0.0/src/value.bend as Value
import ../laws/NeedsComeFirst.bend as Laws
import ../main.bend as T
import ../src/input.bend as I
import ../src/declared.bend as Declared
import ../src/route.bend as R
import ../src/headers.bend as Headers
import 0x378b2040883422522511f5be27114c6b/src/check.bend as Check
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../laws/defs/Places.bend as Places
import ./lemmas/Twice.bend as Twice
import ./lemmas/Headers.bend as Looked

def Laws.need_route(
  _A,
  _needed,
  _missing,
  _others,
  _find,
  _verb,
  _path,
  _id,
  _says,
  _inputs,
  _status,
  _answer,
  _handler
):
  {==}

def Laws.twice_refused(
  _A,
  needed,
  missing,
  _others,
  find,
  _verb,
  _path,
  _id,
  _says,
  inputs,
  status,
  answer,
  handler,
  parts,
  query,
  headers,
  body,
  twice
):
  %Equal.sym(Bool, I.twice(needed, headers), True{}, twice)
    : {T.met(_A, needed, missing, find, _,
        I.given(needed, parts, query, headers, Bytes.from_string("")),
        value => T.on(inputs, status, answer, handler(value),
          R.Asked{parts, query, headers, body}))
      == T.unread(missing) : IO(R.Said)}
  {==}

def Laws.twice_seen(
  before,
  name,
  says,
  presence,
  shape,
  after,
  first,
  one,
  value,
  between,
  two,
  other,
  last,
  is_one,
  is_two
):
  +key = String.to_lower(name)
  +headers = List.append(&2, Http.Header, first, Http.H{one, value}
    <> List.append(&2, Http.Header, between, Http.H{two, other} <> last))
  Twice.seen_after(before,
    I.Input{I.Header{}, S.Field{name, says, presence, shape}} <> after, headers,
    Equal.cong(Bool, Bool, xx => Bool.or(xx, I.twice(after, headers)),
      I.again(headers, key), True{},
      Equal.trans(Bool, I.again(headers, key),
        Looked.several(I.every(Places.in_small(headers), key)), True{},
        Looked.again_is(headers, key),
        Twice.two_found(first, one, value, between, two, other, last, key,
          is_one, is_two))))

# `find` on inputs that don't fit is not run, whether or not a header came twice
law unfit_met:
  for -A: Data
  for inputs: List<&2, I.Input>
  for missing: Declared.Refusal()
  for find: I.Takes(inputs, IO(T.Reply<A>))
  for doubled: Bool
  for errors: List<&2, Value.Json>
  for next: A -> IO(R.Said)
  {T.met(A, inputs, missing, find, doubled, Check.Wrong{errors}, next)
    == T.unread(missing) : IO(R.Said)}

def unfit_met(_A, _inputs, _missing, _find, doubled, _errors, _next):
  match doubled:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.unfit_refused(
  _A,
  needed,
  missing,
  _others,
  find,
  _verb,
  _path,
  _id,
  _says,
  inputs,
  status,
  answer,
  handler,
  parts,
  query,
  headers,
  body,
  errors,
  wrong
):
  %Equal.sym(Check.Read<I.Given(needed)>,
    I.given(needed, parts, query, headers, Bytes.from_string("")),
    Check.Wrong{errors}, wrong)
    : {T.met(_A, needed, missing, find, I.twice(needed, headers), _,
        value => T.on(inputs, status, answer, handler(value),
          R.Asked{parts, query, headers, body}))
      == T.unread(missing) : IO(R.Said)}
  unfit_met(_A, needed, missing, find, I.twice(needed, headers), errors,
    value => T.on(inputs, status, answer, handler(value),
      R.Asked{parts, query, headers, body}))

def Laws.missing_said(_status, _why):
  {==}

def Laws.found_read(
  _A,
  needed,
  missing,
  _others,
  find,
  _verb,
  _path,
  _id,
  _says,
  inputs,
  status,
  answer,
  handler,
  parts,
  query,
  headers,
  body,
  values,
  once,
  good
):
  %Equal.sym(Bool, I.twice(needed, headers), False{}, once)
    : {T.met(_A, needed, missing, find, _,
        I.given(needed, parts, query, headers, Bytes.from_string("")),
        value => T.on(inputs, status, answer, handler(value),
          R.Asked{parts, query, headers, body}))
      == IO.bind(T.Reply<_A>, R.Said,
        I.run(needed, IO(T.Reply<_A>), find, values),
        got => T.found(_A, got, Nil{}, value => T.on(inputs, status, answer,
          handler(value), R.Asked{parts, query, headers, body})))
      : IO(R.Said)}
  %Equal.sym(Check.Read<I.Given(needed)>,
    I.given(needed, parts, query, headers, Bytes.from_string("")),
    Check.Good{values}, good)
    : {T.met(_A, needed, missing, find, False{}, _,
        value => T.on(inputs, status, answer, handler(value),
          R.Asked{parts, query, headers, body}))
      == IO.bind(T.Reply<_A>, R.Said,
        I.run(needed, IO(T.Reply<_A>), find, values),
        got => T.found(_A, got, Nil{}, value => T.on(inputs, status, answer,
          handler(value), R.Asked{parts, query, headers, body})))
      : IO(R.Said)}
  {==}

def Laws.refusal_stops(_A, _status, _why, _headers, _next):
  {==}

def Laws.problems_stop(_A, _status, _problems, _headers, _next):
  {==}

def Laws.missing_shaped(_shape, _told, _status, _why):
  {==}

def Laws.refused_shaped(_A, _shape, _told, _status, _why, _headers, _next):
  {==}

def Laws.value_goes_on(_A, _value, _headers, _next):
  {==}

def Laws.headers_kept(_A, _more, _reply, _headers, _next):
  {==}

# whether something is wrong
def is_some(found: Maybe<&2, String>) -> Bool:
  match found:
    case None{}:
      False{}
    case Some{_}:
      True{}

# nothing wrong with either of two is nothing wrong with the first
law first_none:
  for one: Maybe<&2, String>
  for +two: Maybe<&2, String>
  for +sound: {T.first_wrong(one, two) == None{} : Maybe<&2, String>}
  {one == None{} : Maybe<&2, String>}

def first_none(one, two, sound):
  match one:
    case None{}:
      {==}
    case Some{+why}:
      Empty.absurd({Some{why} == None{} : Maybe<&2, String>},
        Bools.absurd(Equal.cong(Maybe<&2, String>, Bool, xx => is_some(xx),
          Some{why}, None{}, sound)))

# nor with the second
law second_none:
  for one: Maybe<&2, String>
  for +two: Maybe<&2, String>
  for +sound: {T.first_wrong(one, two) == None{} : Maybe<&2, String>}
  {two == None{} : Maybe<&2, String>}

def second_none(one, two, sound):
  match one:
    case None{}:
      sound
    case Some{+why}:
      Empty.absurd({two == None{} : Maybe<&2, String>},
        Bools.absurd(Equal.cong(Maybe<&2, String>, Bool, xx => is_some(xx),
          Some{why}, None{}, sound)))

# nothing misplaced is no input in the body
law placed:
  for body: Bool
  for sound: {T.misplaced(body) == None{} : Maybe<&2, String>}
  {body == False{} : Bool}

def placed(body, sound):
  match body:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool},
        Bools.absurd(Equal.cong(Maybe<&2, String>, Bool, xx => is_some(xx),
          T.misplaced(True{}), None{}, sound)))

def Laws.sound_need(needed, refused, status, path, inputs, answer, sound):
  +all = List.append(&2, I.Input, needed, inputs)
  +own = Declared.refused(status, path, inputs, answer)
  +body = T.misplaced(I.body.any(needed))
  +alone = Declared.trouble("/", needed, E.record([]))
  +both = T.first_wrong(Declared.trouble(path, all, answer),
    Declared.misrefused(refused, status, all))
  +without_body = T.first_wrong(alone, both)
  +without_own = T.first_wrong(body, without_body)
  +rest = second_none(own, without_own, sound)
  (first_none(own, without_own, sound),
    placed(I.body.any(needed), first_none(body, without_body, rest)),
    first_none(alone, both, second_none(body, without_body, rest)))
