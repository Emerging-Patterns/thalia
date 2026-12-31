# proofs of laws/FirstRouteAnswers.bend
import Base
import ezhttp@0.60.0.0/src/http.bend as Http
import ezhttp@0.60.0.0/src/qs.bend as Qs
import 0x1e8eeff0ecfeaa56788a575ea7eb0cdc/src/facts/bools.bend as Bools
import 0x1e8eeff0ecfeaa56788a575ea7eb0cdc/src/facts/text.bend as Text
import ../laws/FirstRouteAnswers.bend as Laws
import ../laws/defs/Finding.bend as Defs
import ../src/document.bend as D
import ../src/route.bend as R
import ./lemmas/Near.bend as Near

# one more route that doesn't answer leaves what the others give, once its
# method was noted or not
law passed_none:
  for +slots: Maybe<&2, List<&2, Qs.Kv()>>
  for +same: Bool
  for +verb: String
  for run: R.Asked -> IO(R.Said)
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
      Empty.absurd({R.Here{run, pairs} == R.Elsewhere{others(verb <> seen)}
        : R.Found}, Bools.absurd(none))

# or a route that answers after it
law passed_first:
  for +slots: Maybe<&2, List<&2, Qs.Kv()>>
  for +same: Bool
  for +verb: String
  for run: R.Asked -> IO(R.Said)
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
      Empty.absurd({R.Here{run, pairs} == wants : R.Found}, Bools.absurd(none))

def Laws.none_found(routes, verb, parts, seen, none):
  match routes:
    case Nil{}:
      {==}
    case Con{R.Route{D.Doc{+of, +path, _, _, _, _, _, _, _}, run}, more}:
      +slots = R.slots(String.split(path, '/'), parts)
      +this = {Bool.and(Defs.known(path, parts), String.eq(of, verb)) : Bool}
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>, R.matched(path, parts),
        R.slots(String.split(path, '/'), parts),
        Near.matched_slots(path, parts)) :
        {R.found(_, String.eq(of, verb), of, run,
          saw => R.find(more, verb, parts, saw), seen)
          == R.Elsewhere{Defs.known_as(more, parts, Bool.pick(List<&2, String>,
            Maybe.is_some(&2, List<&2, Qs.Kv()>, slots), of <> seen, seen))}
          : R.Found}
      passed_none(slots, String.eq(of, verb), of, run,
        saw => R.find(more, verb, parts, saw), seen, saw => Defs.known_as(more, parts, saw),
        Bools.neither_left(this, Defs.any_answers(more, verb, parts), none),
        saw => Laws.none_found(more, verb, parts, saw,
          Bools.neither_right(this, Defs.any_answers(more, verb, parts), none)))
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
  run,
  after,
  parts,
  pairs,
  seen,
  none,
  has
):
  match before:
    case Nil{}:
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>, R.matched(path, parts),
        R.slots(String.split(path, '/'), parts),
        Near.matched_slots(path, parts)) :
        {R.found(_, String.eq(verb, verb), verb, run,
          saw => R.find(after, verb, parts, saw), seen) == R.Here{run, pairs}
          : R.Found}
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>,
        R.slots(String.split(path, '/'), parts), Some{pairs}, has) :
        {R.found(_, String.eq(verb, verb), verb, run,
          saw => R.find(after, verb, parts, saw), seen) == R.Here{run, pairs}
          : R.Found}
      %Equal.sym(Bool, String.eq(verb, verb), True{}, Text.text_same(verb)) :
        {R.found(Some{pairs}, _, verb, run, saw => R.find(after, verb, parts, saw),
          seen) == R.Here{run, pairs} : R.Found}
      {==}
    case Con{R.Route{D.Doc{+of, +at, _, _, _, _, _, _, _}, other}, more}:
      +this = {Bool.and(Defs.known(at, parts), String.eq(of, verb)) : Bool}
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>, R.matched(at, parts),
        R.slots(String.split(at, '/'), parts), Near.matched_slots(at, parts)) :
        {R.found(_, String.eq(of, verb), of, other,
          saw => R.find(List.append(&1, R.Route<R.Sound{}>, more, R.Route{D.Doc{verb, path,
            id, says, inputs, status, answer, refused, sends}, run} <> after), verb,
            parts, saw),
          seen) == R.Here{run, pairs} : R.Found}
      passed_first(R.slots(String.split(at, '/'), parts), String.eq(of, verb),
        of, other,
        saw => R.find(List.append(&1, R.Route<R.Sound{}>, more, R.Route{D.Doc{verb, path,
          id, says, inputs, status, answer, refused, sends}, run} <> after), verb, parts,
          saw),
        seen, R.Here{run, pairs},
        Bools.neither_left(this, Defs.any_answers(more, verb, parts), none),
        saw => Laws.first_found(more, verb, path, id, says, inputs, status,
          answer, refused, sends, run, after, parts, pairs, saw,
          Bools.neither_right(this, Defs.any_answers(more, verb, parts), none),
          has))
    case Con{R.Never{gone, _}, _}:
      match gone:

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
