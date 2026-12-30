# proofs of laws/FirstRouteAnswers.bend
import Base
import ezhttp@0.36.0.0/src/http.bend as Http
import ezhttp@0.36.0.0/src/qs.bend as Qs
import 0x4990ea05bd667d86f68d4f6b5688c2ff/src/facts/bools.bend as Bools
import 0x4990ea05bd667d86f68d4f6b5688c2ff/src/facts/text.bend as Text
import ../laws/FirstRouteAnswers.bend as Laws
import ../laws/defs/Finding.bend as Defs
import ../src/document.bend as D
import ../src/route.bend as R

# one more route that doesn't answer leaves what the others give, once its path
# was seen or not
law passed_none:
  for +slots: Maybe<&2, List<&2, Qs.Kv()>>
  for +same: Bool
  for run: R.Asked -> IO(R.Said)
  for -rest: Bool -> R.Found
  for +seen: Bool
  for -others: Bool
  for +none: {Bool.and(Maybe.is_some(&2, List<&2, Qs.Kv()>, slots), same)
    == False{} : Bool}
  for ih: @+saw: Bool -> {rest(saw) == R.Elsewhere{Bool.or(saw, others)}
    : R.Found}
  {R.found(slots, same, run, rest, seen) == R.Elsewhere{Bool.or(seen,
    Bool.or(Maybe.is_some(&2, List<&2, Qs.Kv()>, slots), others))} : R.Found}

def passed_none(slots, same, run, rest, seen, others, none, ih):
  match slots same seen:
    case None{} _ seen:
      ih(seen)
    case Some{_} False{} True{}:
      ih(True{})
    case Some{_} False{} False{}:
      ih(True{})
    case Some{+pairs} True{} +seen:
      Empty.absurd({R.Here{run, pairs}
        == R.Elsewhere{Bool.or(seen, True{})} : R.Found}, Bools.absurd(none))

# or a route that answers after it
law passed_first:
  for +slots: Maybe<&2, List<&2, Qs.Kv()>>
  for +same: Bool
  for run: R.Asked -> IO(R.Said)
  for -rest: Bool -> R.Found
  for +seen: Bool
  for -wants: R.Found
  for +none: {Bool.and(Maybe.is_some(&2, List<&2, Qs.Kv()>, slots), same)
    == False{} : Bool}
  for ih: @+saw: Bool -> {rest(saw) == wants : R.Found}
  {R.found(slots, same, run, rest, seen) == wants : R.Found}

def passed_first(slots, same, run, rest, seen, wants, none, ih):
  match slots same:
    case None{} _:
      ih(seen)
    case Some{_} False{}:
      ih(True{})
    case Some{+pairs} True{}:
      Empty.absurd({R.Here{run, pairs} == wants : R.Found}, Bools.absurd(none))

def Laws.none_found(routes, verb, parts, seen, none):
  match routes:
    case Nil{}:
      match seen:
        case True{}:
          {==}
        case False{}:
          {==}
    case Con{R.Route{D.Doc{+of, +path, _, _, _, _, _}, run}, more}:
      +slots = R.slots(String.split(path, '/'), parts)
      +this = {Bool.and(Defs.known(path, parts), String.eq(of, verb)) : Bool}
      passed_none(slots, String.eq(of, verb), run,
        saw => R.find(more, verb, parts, saw), seen, Defs.any_known(more, parts),
        Bools.neither_left(this, Defs.any_answers(more, verb, parts), none),
        saw => Laws.none_found(more, verb, parts, saw,
          Bools.neither_right(this, Defs.any_answers(more, verb, parts), none)))

def Laws.first_found(
  before,
  verb,
  path,
  id,
  says,
  inputs,
  status,
  answer,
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
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>,
        R.slots(String.split(path, '/'), parts), Some{pairs}, has) :
        {R.found(_, String.eq(verb, verb), run,
          saw => R.find(after, verb, parts, saw), seen) == R.Here{run, pairs}
          : R.Found}
      %Equal.sym(Bool, String.eq(verb, verb), True{}, Text.text_same(verb)) :
        {R.found(Some{pairs}, _, run, saw => R.find(after, verb, parts, saw),
          seen) == R.Here{run, pairs} : R.Found}
      {==}
    case Con{R.Route{D.Doc{+of, +at, _, _, _, _, _}, other}, more}:
      +this = {Bool.and(Defs.known(at, parts), String.eq(of, verb)) : Bool}
      passed_first(R.slots(String.split(at, '/'), parts), String.eq(of, verb),
        other,
        saw => R.find(List.append(&1, R.Route, more, R.Route{D.Doc{verb, path,
          id, says, inputs, status, answer}, run} <> after), verb, parts, saw),
        seen, R.Here{run, pairs},
        Bools.neither_left(this, Defs.any_answers(more, verb, parts), none),
        saw => Laws.first_found(more, verb, path, id, says, inputs, status,
          answer, run, after, parts, pairs, saw,
          Bools.neither_right(this, Defs.any_answers(more, verb, parts), none),
          has))

def Laws.found_answers(title, version, routes, method, target, body, other):
  %Equal.sym(Bool, String.eq(Qs.target.path(target), "/openapi.json"), False{},
    other) :
    {R.serve.on(_, String.eq(R.verb(method), "GET"), title, version, routes,
      R.verb(method), target, body) == R.answer(R.find(routes, R.verb(method),
        R.parts(String.split(Qs.target.path(target), '/')), False{}),
        Qs.parse(Qs.target.query(target)), body) : IO(Http.Reply)}
  {==}

def Laws.here_answers(_run, _path, _query, _body):
  {==}

def Laws.else_refused(known, _query, _body):
  match known:
    case True{}:
      {==}
    case False{}:
      {==}
