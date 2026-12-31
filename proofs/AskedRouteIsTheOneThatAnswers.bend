# proofs of laws/AskedRouteIsTheOneThatAnswers.bend
import Base
import ezhttp@0.61.0.0/src/qs.bend as Qs
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/bools.bend as Bools
import ../laws/AskedRouteIsTheOneThatAnswers.bend as Laws
import ../laws/defs/Finding.bend as Defs
import ../src/document.bend as D
import ../src/route.bend as R
import ./FirstRouteAnswers.bend as First
import ./lemmas/Near.bend as Near

# one more route that doesn't have both is passed over
law passed:
  for +slots: Maybe<&2, List<&2, Qs.Kv()>>
  for +same: Bool
  for +id: String
  for -rest: Unit -> Maybe<&2, String>
  for -wants: Maybe<&2, String>
  for +none: {Bool.and(Maybe.is_some(&2, List<&2, Qs.Kv()>, slots), same)
    == False{} : Bool}
  for ih: {rest(Unit{}) == wants : Maybe<&2, String>}
  {R.chosen.at(slots, same, id, rest) == wants : Maybe<&2, String>}

def passed(slots, same, id, rest, wants, none, ih):
  match slots same:
    case None{} _:
      ih
    case Some{_} False{}:
      ih
    case Some{_} True{}:
      Empty.absurd({Some{id} == wants : Maybe<&2, String>}, Bools.absurd(none))

# a route that doesn't answer is not the one chosen, whatever else is told of
# it
law passed_route:
  for +of: String
  for +path: String
  for got: R.About & (R.Asked -> IO(R.Said))
  for -docs: List<&2, D.Doc>
  for +verb: String
  for +parts: List<&2, String>
  for -wants: Maybe<&2, String>
  for +none: {Bool.and(Defs.known(path, parts), String.eq(of, verb)) == False{}
    : Bool}
  for ih: {R.chosen(docs, verb, parts) == wants : Maybe<&2, String>}
  {R.chosen(R.whole(of, path, got) <> docs, verb, parts) == wants
    : Maybe<&2, String>}

def passed_route(of, path, got, docs, verb, parts, wants, none, ih):
  (about, run) = got
  match about:
    case R.About{+id, _, _, _, _, _, _, _}:
      +slots = R.slots(String.split(path, '/'), parts)
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>, R.matched(path, parts),
        R.slots(String.split(path, '/'), parts),
        Near.matched_slots(path, parts)) :
        {R.chosen.at(_, String.eq(of, verb), id,
          _u => R.chosen(docs, verb, parts)) == wants : Maybe<&2, String>}
      passed(slots, String.eq(of, verb), id, _u => R.chosen(docs, verb, parts),
        wants, none, ih)

# routes that don't answer leave it to what comes after them. "None of these
# answers" is said as `h` of it, as FirstRouteAnswers' `skipped` says it, so
# that the two halves of a group and what follows it are told apart without
# going through either twice
law over:
  for routes: List<&1, R.Route<R.Sound{}>>
  for -rest: List<&2, D.Doc>
  for +verb: String
  for +parts: List<&2, String>
  for -wants: Maybe<&2, String>
  for -h: Bool -> Bool
  for +top: {h(True{}) == True{} : Bool}
  for +none: {h(Defs.any_answers(routes, verb, parts)) == False{} : Bool}
  for ih: {h(False{}) == False{} : Bool}
    -> {R.chosen(rest, verb, parts) == wants : Maybe<&2, String>}
  {R.chosen(R.told(routes, rest), verb, parts) == wants : Maybe<&2, String>}

def over(routes, rest, verb, parts, wants, h, top, none, ih):
  match routes:
    case Nil{}:
      ih(none)
    case Con{R.Route{+of, +path, about}, more}:
      +this = {Bool.and(Defs.known(path, parts), String.eq(of, verb)) : Bool}
      passed_route(of, path, about(Unit{}), R.told(more, rest), verb, parts,
        wants,
        First.not_this(this, Defs.any_answers(more, verb, parts), h, top, none),
        over(more, rest, verb, parts, wants, h, top,
          First.nor_after(this, Defs.any_answers(more, verb, parts), h, top,
            none), ih))
    case Con{R.Group{_, inner}, more}:
      over(inner, R.told(more, rest), verb, parts, wants,
        had => h(Bool.or(had, Defs.any_answers(more, verb, parts))), top, none,
        later => over(more, rest, verb, parts, wants, h, top, later, ih))
    case Con{R.Never{gone, _}, _}:
      match gone:

def Laws.none_chosen(routes, rest, verb, parts, none):
  over(routes, rest, verb, parts, R.chosen(rest, verb, parts), had => had,
    {==}, none, _none => {==})

def Laws.first_chosen(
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
  rest,
  parts,
  pairs,
  none,
  has,
  same
):
  match before:
    case Nil{}:
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>, R.matched(path, parts),
        R.slots(String.split(path, '/'), parts),
        Near.matched_slots(path, parts)) :
        {R.chosen.at(_, String.eq(verb, verb), id,
          _u => R.chosen(R.told(after, rest), verb, parts)) == Some{id}
          : Maybe<&2, String>}
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>,
        R.slots(String.split(path, '/'), parts), Some{pairs}, has) :
        {R.chosen.at(_, String.eq(verb, verb), id,
          _u => R.chosen(R.told(after, rest), verb, parts)) == Some{id}
          : Maybe<&2, String>}
      %Equal.sym(Bool, String.eq(verb, verb), True{}, same) :
        {R.chosen.at(Some{pairs}, _, id,
          _u => R.chosen(R.told(after, rest), verb, parts)) == Some{id}
          : Maybe<&2, String>}
      {==}
    case Con{R.Route{+of, +at, about}, more}:
      +this = {Bool.and(Defs.known(at, parts), String.eq(of, verb)) : Bool}
      passed_route(of, at, about(Unit{}),
        R.told(List.append(&1, R.Route<R.Sound{}>, more,
          R.made(R.Sound{}, D.Doc{verb, path, id, says, inputs, status, answer,
            refused, sends, tag}, run) <> after), rest),
        verb, parts, Some{id},
        Bools.neither_left(this, Defs.any_answers(more, verb, parts), none),
        Laws.first_chosen(more, verb, path, id, says, inputs, status, answer,
          refused, sends, tag, run, after, rest, parts, pairs,
          Bools.neither_right(this, Defs.any_answers(more, verb, parts), none),
          has, same))
    case Con{R.Group{_, inner}, more}:
      over(inner, R.told(List.append(&1, R.Route<R.Sound{}>, more,
          R.made(R.Sound{}, D.Doc{verb, path, id, says, inputs, status, answer, refused,
            sends, tag}, run) <> after), rest),
        verb, parts, Some{id},
        had => Bool.or(had, Defs.any_answers(more, verb, parts)), {==}, none,
        later => Laws.first_chosen(more, verb, path, id, says, inputs, status,
          answer, refused, sends, tag, run, after, rest, parts, pairs, later,
          has, same))
    case Con{R.Never{gone, _}, _}:
      match gone:

def Laws.group_opened(tag, inner, after, rest):
  {==}

def Laws.document_unasked(docs, method, target, document):
  %Equal.sym(Bool, String.eq(Qs.target.path(target), "/openapi.json"), True{},
    document) :
    {R.asked.on(_, docs, method, target) == None{} : Maybe<&2, String>}
  {==}

def Laws.route_asked(docs, method, target, other):
  %Equal.sym(Bool, String.eq(Qs.target.path(target), "/openapi.json"), False{},
    other) :
    {R.asked.on(_, docs, method, target)
      == R.own(docs, R.chosen(docs, R.verb(method),
        R.parts(String.split(Qs.target.path(target), '/'))))
      : Maybe<&2, String>}
  {==}

def Laws.none_named(docs):
  {==}

def Laws.own_id(docs, id, alone):
  %Equal.sym(Bool, R.shared(id, docs), False{}, alone) :
    {Some{Bool.pick(String, _, "", id)} == Some{id} : Maybe<&2, String>}
  {==}

def Laws.shared_blank(docs, id, twice):
  %Equal.sym(Bool, R.shared(id, docs), True{}, twice) :
    {Some{Bool.pick(String, _, "", id)} == Some{""} : Maybe<&2, String>}
  {==}

# what is True or-ed with False is True
law alone_true:
  for aa: Bool
  for hh: {Bool.or(aa, False{}) == True{} : Bool}
  {aa == True{} : Bool}

def alone_true(aa, hh):
  match aa:
    case True{}:
      {==}
    case False{}:
      hh

# a truth or-ed with True is True
law or_true:
  for aa: Bool
  {Bool.or(aa, True{}) == True{} : Bool}

def or_true(aa):
  match aa:
    case True{}:
      {==}
    case False{}:
      {==}

# a name that a later route has is found after those before it
law named_later:
  for between: List<&2, D.Doc>
  for two: D.Doc
  for after: List<&2, D.Doc>
  for +id: String
  for +second: {R.named(id, [two]) == True{} : Bool}
  {R.named(id, List.append(&2, D.Doc, between, two <> after)) == True{} : Bool}

def named_later(between, two, after, id, second):
  match between:
    case Nil{}:
      match two:
        case D.Doc{_, _, +other, _, _, _, _, _, _, _}:
          %Equal.sym(Bool, String.eq(other, id), True{},
            alone_true(String.eq(other, id), second)) :
            {Bool.or(_, R.named(id, after)) == True{} : Bool}
          {==}
    case Con{D.Doc{_, _, +other, _, _, _, _, _, _, _}, more}:
      %Equal.sym(Bool,
        R.named(id, List.append(&2, D.Doc, more, two <> after)), True{},
        named_later(more, two, after, id, second)) :
        {Bool.or(String.eq(other, id), _) == True{} : Bool}
      or_true(String.eq(other, id))

# what both ways of telling whether an id is shared give is what is given
law either_way:
  for +hit: Bool
  for +id: String
  for -more: List<&2, D.Doc>
  for -rest: Unit -> Bool
  for -wants: Bool
  for first: {R.named(id, more) == wants : Bool}
  for other: {rest(Unit{}) == wants : Bool}
  {R.shared.at(hit, id, more, rest) == wants : Bool}

def either_way(hit, id, more, rest, wants, first, other):
  match hit:
    case True{}:
      first
    case False{}:
      other

def Laws.two_share(before, one, between, two, after, id, first, second):
  match before:
    case Nil{}:
      match one:
        case D.Doc{_, _, +other, _, _, _, _, _, _, _}:
          %Equal.sym(Bool, String.eq(other, id), True{},
            alone_true(String.eq(other, id), first)) :
            {R.shared.at(_, id,
              List.append(&2, D.Doc, between, two <> after),
              _u => R.shared(id,
                List.append(&2, D.Doc, between, two <> after)))
              == True{} : Bool}
          named_later(between, two, after, id, second)
    case Con{D.Doc{_, _, +other, _, _, _, _, _, _, _}, +more}:
      +tail = {one <> List.append(&2, D.Doc, between, two <> after)
        : List<&2, D.Doc>}
      either_way(String.eq(other, id), id, List.append(&2, D.Doc, more, tail),
        _u => R.shared(id, List.append(&2, D.Doc, more, tail)), True{},
        named_later(more, one, List.append(&2, D.Doc, between, two <> after),
          id, first),
        Laws.two_share(more, one, between, two, after, id, first, second))

def Laws.one_alone(before, one, after, id, unnamed, unfollowed, clear):
  match before:
    case Nil{}:
      match one:
        case D.Doc{_, _, +other, _, _, _, _, _, _, _}:
          either_way(String.eq(other, id), id, after,
            _u => R.shared(id, after), False{}, unfollowed, clear)
    case Con{D.Doc{_, _, +other, _, _, _, _, _, _, _}, +more}:
      +tail = {one <> after : List<&2, D.Doc>}
      %Equal.sym(Bool, String.eq(other, id), False{},
        Bools.neither_left(String.eq(other, id), R.named(id, more), unnamed)) :
        {R.shared.at(_, id, List.append(&2, D.Doc, more, tail),
          _u => R.shared(id, List.append(&2, D.Doc, more, tail))) == False{}
          : Bool}
      Laws.one_alone(more, one, after, id,
        Bools.neither_right(String.eq(other, id), R.named(id, more), unnamed),
        unfollowed, clear)

def Laws.each_asked(docs, method, target, more):
  {==}

def Laws.of_the_routes(routes, requests):
  {==}
