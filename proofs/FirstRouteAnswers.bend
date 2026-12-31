# proofs of laws/FirstRouteAnswers.bend
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/bools.bend as Bools
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/shape.bend as S
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/text.bend as Text
import ../laws/FirstRouteAnswers.bend as Laws
import ../laws/defs/Finding.bend as Defs
import ../src/declared.bend as Declared
import ../src/document.bend as D
import ../src/input.bend as I
import ../src/route.bend as R
import ./lemmas/Near.bend as Near

# one more route that doesn't answer leaves what the others give, once its
# method was noted or not
law passed_none:
  for +slots: Maybe<&2, List<&2, Qs.Kv()>>
  for +same: Bool
  for +verb: String
  for run: Unit -> R.About & (R.Asked -> IO(R.Said))
  for -rest: List<&2, String> -> R.Found
  for +seen: List<&2, String>
  for -others: List<&2, String> -> List<&2, String>
  for +none: {Bool.and(Maybe.is_some(&2, List<&2, Qs.Kv()>, slots), same)
    == False{} : Bool}
  for ih: @+saw: List<&2, String> -> {rest(saw) == R.Elsewhere{others(saw)}
    : R.Found}
  {R.found(slots, same, verb, run, rest, seen)
    == R.Elsewhere{others(Bool.pick(List<&2, String>,
      Maybe.is_some(&2, List<&2, Qs.Kv()>, slots), verb <> seen, seen))}
    : R.Found}

def passed_none(slots, same, verb, run, rest, seen, others, none, ih):
  match slots same:
    case None{} _:
      ih(seen)
    case Some{_} False{}:
      ih(verb <> seen)
    case Some{+pairs} True{}:
      Empty.absurd({R.Here{R.does(run(Unit{})), pairs} == R.Elsewhere{others(verb <> seen)}
        : R.Found}, Bools.absurd(none))

# or a route that answers after it
law passed_first:
  for +slots: Maybe<&2, List<&2, Qs.Kv()>>
  for +same: Bool
  for +verb: String
  for run: Unit -> R.About & (R.Asked -> IO(R.Said))
  for -rest: List<&2, String> -> R.Found
  for +seen: List<&2, String>
  for -wants: R.Found
  for +none: {Bool.and(Maybe.is_some(&2, List<&2, Qs.Kv()>, slots), same)
    == False{} : Bool}
  for ih: @+saw: List<&2, String> -> {rest(saw) == wants : R.Found}
  {R.found(slots, same, verb, run, rest, seen) == wants : R.Found}

def passed_first(slots, same, verb, run, rest, seen, wants, none, ih):
  match slots same:
    case None{} _:
      ih(seen)
    case Some{_} False{}:
      ih(verb <> seen)
    case Some{+pairs} True{}:
      Empty.absurd({R.Here{R.does(run(Unit{})), pairs} == wants : R.Found}, Bools.absurd(none))

# "None of these answers" is said of a list as `h` of it, with `h(True{})` true:
# so the two halves of a group and what follows it are told apart without going
# through either twice. A route that would answer can't be among them
law not_this:
  for +this: Bool
  for -rest: Bool
  for -h: Bool -> Bool
  for +top: {h(True{}) == True{} : Bool}
  for none: {h(Bool.or(this, rest)) == False{} : Bool}
  {this == False{} : Bool}

def not_this(this, rest, h, top, none):
  match this:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.absurd(
        Equal.trans(Bool, True{}, h(True{}), False{},
          Equal.sym(Bool, h(True{}), True{}, top), none)))

# and the same holds of those after it
law nor_after:
  for +this: Bool
  for -rest: Bool
  for -h: Bool -> Bool
  for +top: {h(True{}) == True{} : Bool}
  for none: {h(Bool.or(this, rest)) == False{} : Bool}
  {h(rest) == False{} : Bool}

def nor_after(this, rest, h, top, none):
  match this:
    case False{}:
      none
    case True{}:
      Empty.absurd({h(rest) == False{} : Bool}, Bools.absurd(
        Equal.trans(Bool, True{}, h(True{}), False{},
          Equal.sym(Bool, h(True{}), True{}, top), none)))

# routes that don't answer leave it to what comes after them
law skipped:
  for routes: List<&1, R.Route<R.Sound{}>>
  for +verb: String
  for +parts: List<&2, String>
  for +seen: List<&2, String>
  for -next: List<&2, String> -> R.Found
  for -wants: R.Found
  for -h: Bool -> Bool
  for +top: {h(True{}) == True{} : Bool}
  for +none: {h(Defs.any_answers(routes, verb, parts)) == False{} : Bool}
  for ih: {h(False{}) == False{} : Bool}
    -> @+saw: List<&2, String> -> {next(saw) == wants : R.Found}
  {R.find.then(routes, verb, parts, seen, next) == wants : R.Found}

def skipped(routes, verb, parts, seen, next, wants, h, top, none, ih):
  match routes:
    case Nil{}:
      ih(none, seen)
    case Con{R.Route{+of, +at, run}, more}:
      +this = {Bool.and(Defs.known(at, parts), String.eq(of, verb)) : Bool}
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>, R.matched(at, parts),
        R.slots(String.split(at, '/'), parts), Near.matched_slots(at, parts)) :
        {R.found(_, String.eq(of, verb), of, run,
          saw => R.find.then(more, verb, parts, saw, next), seen) == wants
          : R.Found}
      passed_first(R.slots(String.split(at, '/'), parts), String.eq(of, verb),
        of, run, saw => R.find.then(more, verb, parts, saw, next), seen, wants,
        not_this(this, Defs.any_answers(more, verb, parts), h, top, none),
        saw => skipped(more, verb, parts, saw, next, wants, h, top,
          nor_after(this, Defs.any_answers(more, verb, parts), h, top, none),
          ih))
    case Con{R.Group{_, inner}, more}:
      skipped(inner, verb, parts, seen,
        saw => R.find.then(more, verb, parts, saw, next), wants,
        had => h(Bool.or(had, Defs.any_answers(more, verb, parts))), top, none,
        rest => saw => skipped(more, verb, parts, saw, next, wants, h, top,
          rest, ih))
    case Con{R.Never{gone, _}, _}:
      match gone:

# when no route answers, the methods of those of the path are noted for what
# comes after them
law unanswered:
  for routes: List<&1, R.Route<R.Sound{}>>
  for +verb: String
  for +parts: List<&2, String>
  for +seen: List<&2, String>
  for -next: List<&2, String> -> R.Found
  for -others: List<&2, String> -> List<&2, String>
  for -h: Bool -> Bool
  for +top: {h(True{}) == True{} : Bool}
  for +none: {h(Defs.any_answers(routes, verb, parts)) == False{} : Bool}
  for ih: {h(False{}) == False{} : Bool}
    -> @+saw: List<&2, String> -> {next(saw) == R.Elsewhere{others(saw)}
      : R.Found}
  {R.find.then(routes, verb, parts, seen, next)
    == R.Elsewhere{others(Defs.known_as(routes, parts, seen))} : R.Found}

def unanswered(routes, verb, parts, seen, next, others, h, top, none, ih):
  match routes:
    case Nil{}:
      ih(none, seen)
    case Con{R.Route{+of, +path, run}, more}:
      +slots = R.slots(String.split(path, '/'), parts)
      +this = {Bool.and(Defs.known(path, parts), String.eq(of, verb)) : Bool}
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>, R.matched(path, parts),
        R.slots(String.split(path, '/'), parts),
        Near.matched_slots(path, parts)) :
        {R.found(_, String.eq(of, verb), of, run,
          saw => R.find.then(more, verb, parts, saw, next), seen)
          == R.Elsewhere{others(Defs.known_as(more, parts,
            Bool.pick(List<&2, String>, Maybe.is_some(&2, List<&2, Qs.Kv()>,
              slots), of <> seen, seen)))} : R.Found}
      passed_none(slots, String.eq(of, verb), of, run,
        saw => R.find.then(more, verb, parts, saw, next), seen,
        saw => others(Defs.known_as(more, parts, saw)),
        not_this(this, Defs.any_answers(more, verb, parts), h, top, none),
        saw => unanswered(more, verb, parts, saw, next, others, h, top,
          nor_after(this, Defs.any_answers(more, verb, parts), h, top, none),
          ih))
    case Con{R.Group{_, inner}, more}:
      unanswered(inner, verb, parts, seen,
        saw => R.find.then(more, verb, parts, saw, next),
        saw => others(Defs.known_as(more, parts, saw)),
        had => h(Bool.or(had, Defs.any_answers(more, verb, parts))), top, none,
        rest => saw => unanswered(more, verb, parts, saw, next, others, h, top,
          rest, ih))
    case Con{R.Never{gone, _}, _}:
      match gone:

def Laws.none_found(routes, verb, parts, seen, none):
  unanswered(routes, verb, parts, seen, saw => R.Elsewhere{saw}, saw => saw,
    had => had, {==}, none, _none => _saw => {==})

# the route after those that don't answer is the one found
law first_then:
  for before: List<&1, R.Route<R.Sound{}>>
  for +verb: String
  for +path: String
  for id: String
  for says: String
  for inputs: List<&2, I.Input>
  for status: U32
  for answer: S.Shape
  for +refused: List<&2, Declared.Refusal()>
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  for run: R.Asked -> IO(R.Said)
  for after: List<&1, R.Route<R.Sound{}>>
  for +parts: List<&2, String>
  for +pairs: List<&2, Qs.Kv()>
  for +seen: List<&2, String>
  for -next: List<&2, String> -> R.Found
  for +none: {Defs.any_answers(before, verb, parts) == False{} : Bool}
  for +has: {R.slots(String.split(path, '/'), parts) == Some{pairs}
    : Maybe<&2, List<&2, Qs.Kv()>>}
  {R.find.then(List.append(&1, R.Route<R.Sound{}>, before,
    R.made(R.Sound{}, D.Doc{verb, path, id, says, inputs, status, answer, refused, sends,
      tag}, run) <> after), verb, parts, seen, next)
    == R.Here{run, pairs} : R.Found}

def first_then(
  before,
  verb,
  path,
  id,
  says,
  inputs,
  status,
  answer,
  refused,
  sends,
  tag,
  run,
  after,
  parts,
  pairs,
  seen,
  next,
  none,
  has
):
  match before:
    case Nil{}:
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>, R.matched(path, parts),
        R.slots(String.split(path, '/'), parts),
        Near.matched_slots(path, parts)) :
        {R.found(_, String.eq(verb, verb), verb, _u => (R.About{id, says, inputs, status, answer, refused, sends,
            tag}, run),
          saw => R.find.then(after, verb, parts, saw, next), seen)
          == R.Here{run, pairs} : R.Found}
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>,
        R.slots(String.split(path, '/'), parts), Some{pairs}, has) :
        {R.found(_, String.eq(verb, verb), verb, _u => (R.About{id, says, inputs, status, answer, refused, sends,
            tag}, run),
          saw => R.find.then(after, verb, parts, saw, next), seen)
          == R.Here{run, pairs} : R.Found}
      %Equal.sym(Bool, String.eq(verb, verb), True{}, Text.text_same(verb)) :
        {R.found(Some{pairs}, _, verb, _u => (R.About{id, says, inputs, status, answer, refused, sends,
            tag}, run),
          saw => R.find.then(after, verb, parts, saw, next), seen)
          == R.Here{run, pairs} : R.Found}
      {==}
    case Con{R.Route{+of, +at, other}, more}:
      +this = {Bool.and(Defs.known(at, parts), String.eq(of, verb)) : Bool}
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>, R.matched(at, parts),
        R.slots(String.split(at, '/'), parts), Near.matched_slots(at, parts)) :
        {R.found(_, String.eq(of, verb), of, other,
          saw => R.find.then(List.append(&1, R.Route<R.Sound{}>, more,
            R.made(R.Sound{}, D.Doc{verb, path, id, says, inputs, status, answer, refused,
              sends, tag}, run) <> after), verb, parts, saw, next), seen)
          == R.Here{run, pairs} : R.Found}
      passed_first(R.slots(String.split(at, '/'), parts), String.eq(of, verb),
        of, other,
        saw => R.find.then(List.append(&1, R.Route<R.Sound{}>, more,
          R.made(R.Sound{}, D.Doc{verb, path, id, says, inputs, status, answer, refused,
            sends, tag}, run) <> after), verb, parts, saw, next),
        seen, R.Here{run, pairs},
        Bools.neither_left(this, Defs.any_answers(more, verb, parts), none),
        saw => first_then(more, verb, path, id, says, inputs, status, answer,
          refused, sends, tag, run, after, parts, pairs, saw, next,
          Bools.neither_right(this, Defs.any_answers(more, verb, parts), none),
          has))
    case Con{R.Group{_, inner}, more}:
      skipped(inner, verb, parts, seen,
        saw => R.find.then(List.append(&1, R.Route<R.Sound{}>, more,
          R.made(R.Sound{}, D.Doc{verb, path, id, says, inputs, status, answer, refused,
            sends, tag}, run) <> after), verb, parts, saw, next),
        R.Here{run, pairs},
        had => Bool.or(had, Defs.any_answers(more, verb, parts)), {==}, none,
        rest => saw => first_then(more, verb, path, id, says, inputs, status,
          answer, refused, sends, tag, run, after, parts, pairs, saw, next,
          rest, has))
    case Con{R.Never{gone, _}, _}:
      match gone:

def Laws.first_found(
  before,
  verb,
  path,
  id,
  says,
  inputs,
  status,
  answer,
  refused,
  sends,
  tag,
  run,
  after,
  parts,
  pairs,
  seen,
  none,
  has
):
  first_then(before, verb, path, id, says, inputs, status, answer, refused,
    sends, tag, run, after, parts, pairs, seen, saw => R.Elsewhere{saw}, none,
    has)

def Laws.found_answers(
  title,
  version,
  routes,
  method,
  target,
  headers,
  body,
  other
):
  %Equal.sym(Bool, String.eq(Qs.target.path(target), "/openapi.json"), False{},
    other) :
    {R.serve.on(_, String.eq(R.verb(method), "GET"), said => R.reply(said),
      docs => D.document(title, version, docs), routes, R.verb(method), target,
      (headers, body))
      == R.answer(R.find(routes, R.verb(method),
        R.parts(String.split(Qs.target.path(target), '/')), Nil{}),
        Qs.parse(Qs.target.query(target)), headers, body) : IO(Http.Reply)}
  {==}

def Laws.here_answers(_run, _path, _query, _headers, _body):
  {==}

def Laws.else_refused(_query, _headers, _body):
  {==}
