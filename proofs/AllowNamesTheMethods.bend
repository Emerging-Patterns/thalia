# proofs of laws/AllowNamesTheMethods.bend
import Base
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/declared.bend as Shapes
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/bools.bend as Bools
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/text.bend as Text
import ../laws/AllowNamesTheMethods.bend as Laws
import ../laws/defs/Finding.bend as Defs
import ../src/document.bend as D
import ../src/input.bend as I
import ../src/route.bend as R

# nothing more is none more
law or_none:
  for +one: Bool
  {one == Bool.or(one, False{}) : Bool}

# by the cases of one
def or_none(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# a method was noted before, or is this route's, or one's after it
law noted:
  for +known: Bool
  for +same: Bool
  for +seen: Bool
  for -others: Bool
  {Bool.or(Bool.or(Bool.and(known, same), seen), others)
    == Bool.or(seen, Bool.or(Bool.and(known, same), others)) : Bool}

# by the cases of known, same and seen
def noted(known, same, seen, others):
  match known same seen:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} _:
      {==}
    case False{} _ _:
      {==}

# what is noted with a route has its method when the path is its
law noted_has:
  for +known: Bool
  for +verb: String
  for +seen: List<&2, String>
  for +method: String
  {Shapes.has(method, Bool.pick(List<&2, String>, known, verb <> seen, seen))
    == Bool.or(Bool.and(known, String.eq(verb, method)),
      Shapes.has(method, seen)) : Bool}

# by the cases of known, with Text.same_back
def noted_has(known, verb, seen, method):
  match known:
    case False{}:
      {==}
    case True{}:
      Equal.cong(Bool, Bool, xx => Bool.or(xx, Shapes.has(method, seen)),
        String.eq(method, verb), String.eq(verb, method),
        Text.same_back(method, verb))

# two of three, either way round
law either:
  for +one: Bool
  for -two: Bool
  for -three: Bool
  {Bool.or(one, Bool.or(two, three)) == Bool.or(Bool.or(one, two), three)
    : Bool}

def either(one, two, three):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# what holds of the methods noted after some routes: what `f` makes of them is
# what `g` makes of whether the method is among those from before or the routes'
law known_then:
  for routes: List<&1, R.Route<R.Sound{}>>
  for +parts: List<&2, String>
  for +seen: List<&2, String>
  for +method: String
  for -X: Data
  for -f: List<&2, String> -> X
  for -g: Bool -> X
  for ih: @+saw: List<&2, String> -> {f(saw) == g(Shapes.has(method, saw)) : X}
  {f(Defs.known_as(routes, parts, seen))
    == g(Bool.or(Shapes.has(method, seen),
      Defs.any_answers(routes, method, parts))) : X}

def known_then(routes, parts, seen, method, X, f, g, ih):
  match routes:
    case Nil{}:
      %or_none(Shapes.has(method, seen)) :
        {f(seen) == g(_) : X}
      ih(seen)
    case Con{R.Route{D.Doc{+of, +path, _, _, _, _, _, _, _, _}, _}, more}:
      +known = {Defs.known(path, parts) : Bool}
      +now = {Bool.pick(List<&2, String>, known, of <> seen, seen)
        : List<&2, String>}
      %noted(known, String.eq(of, method), Shapes.has(method, seen),
        Defs.any_answers(more, method, parts)) :
        {f(Defs.known_as(more, parts, now)) == g(_) : X}
      %noted_has(known, of, seen, method) :
        {f(Defs.known_as(more, parts, now))
          == g(Bool.or(_, Defs.any_answers(more, method, parts))) : X}
      known_then(more, parts, now, method, X, f, g, ih)
    case Con{R.Group{_, inner}, more}:
      %Equal.sym(Bool,
        Bool.or(Shapes.has(method, seen), Bool.or(
          Defs.any_answers(inner, method, parts),
          Defs.any_answers(more, method, parts))),
        Bool.or(Bool.or(Shapes.has(method, seen),
          Defs.any_answers(inner, method, parts)),
          Defs.any_answers(more, method, parts)),
        either(Shapes.has(method, seen), Defs.any_answers(inner, method, parts),
          Defs.any_answers(more, method, parts))) :
        {f(Defs.known_as(more, parts, Defs.known_as(inner, parts, seen)))
          == g(_) : X}
      known_then(inner, parts, seen, method, X,
        saw => f(Defs.known_as(more, parts, saw)),
        had => g(Bool.or(had, Defs.any_answers(more, method, parts))),
        saw => known_then(more, parts, saw, method, X, f, g, ih))
    case Con{R.Never{gone, _}, _}:
      match gone:

def Laws.known_exactly(routes, parts, seen, method):
  known_then(routes, parts, seen, method, Bool,
    saw => Shapes.has(method, saw), had => had, _saw => {==})

def Laws.others_told(_verb, _more, _query, _headers, _body):
  {==}

# a text left out because it is in a list is found there all the same
law has_past:
  for +there: Bool
  for +same: Bool
  for +txt: String
  for +more: List<&2, String>
  for +name: String
  for +at: {Shapes.has(txt, more) == there : Bool}
  for +ee: {String.eq(name, txt) == same : Bool}
  for +ih: {Shapes.has(name, R.once(more)) == Shapes.has(name, more) : Bool}
  {Shapes.has(name, I.with(String, Bool.not(there), txt, R.once(more)))
    == Bool.or(same, Shapes.has(name, more)) : Bool}

# by the cases of there and same
def has_past(there, same, txt, more, name, at, ee, ih):
  match there same:
    case False{} _:
      %ee : {Bool.or(String.eq(name, txt), Shapes.has(name, R.once(more)))
        == Bool.or(_, Shapes.has(name, more)) : Bool}
      Equal.cong(Bool, Bool, xx => Bool.or(String.eq(name, txt), xx),
        Shapes.has(name, R.once(more)), Shapes.has(name, more), ih)
    case True{} False{}:
      ih
    case True{} True{}:
      Equal.trans(Bool, Shapes.has(name, R.once(more)), Shapes.has(name, more),
        True{}, ih, Equal.trans(Bool, Shapes.has(name, more),
          Shapes.has(txt, more), True{},
          Equal.cong(String, Bool, xx => Shapes.has(xx, more), name, txt,
            Text.text_equal(name, txt, ee)), at))

# a list with each text once has the texts it had
law once_has:
  for +texts: List<&2, String>
  for +name: String
  {Shapes.has(name, R.once(texts)) == Shapes.has(name, texts) : Bool}

# by induction on texts, with has_past
def once_has(texts, name):
  match texts:
    case Nil{}:
      {==}
    case Con{+txt, +more}:
      has_past(Shapes.has(txt, more), String.eq(name, txt), txt, more, name,
        {==}, {==}, once_has(more, name))

# one more is another when it is none of those before
law distinct_past:
  for +there: Bool
  for +txt: String
  for +more: List<&2, String>
  for +at: {Shapes.has(txt, more) == there : Bool}
  for +ih: {Shapes.distinct(R.once(more)) == True{} : Bool}
  {Shapes.distinct(I.with(String, Bool.not(there), txt, R.once(more)))
    == True{} : Bool}

# by the cases of there, with once_has
def distinct_past(there, txt, more, at, ih):
  match there:
    case True{}:
      ih
    case False{}:
      Bools.both(Bool.not(Shapes.has(txt, R.once(more))),
        Shapes.distinct(R.once(more)),
        Equal.cong(Bool, Bool, xx => Bool.not(xx),
          Shapes.has(txt, R.once(more)), False{},
          Equal.trans(Bool, Shapes.has(txt, R.once(more)),
            Shapes.has(txt, more), False{}, once_has(more, txt), at)), ih)

# each text of such a list is there once
law once_distinct:
  for +texts: List<&2, String>
  {Shapes.distinct(R.once(texts)) == True{} : Bool}

# by induction on texts, with distinct_past
def once_distinct(texts):
  match texts:
    case Nil{}:
      {==}
    case Con{+txt, +more}:
      distinct_past(Shapes.has(txt, more), txt, more, {==}, once_distinct(more))

# a list that has one more, or not, has that and the others
law with_has:
  for +cond: Bool
  for +txt: String
  for +more: List<&2, String>
  for +name: String
  {Shapes.has(name, I.with(String, cond, txt, more))
    == Bool.or(Bool.and(cond, String.eq(name, txt)), Shapes.has(name, more))
    : Bool}

# by the cases of cond
def with_has(cond, txt, more, name):
  match cond:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.named_exactly(verbs, method):
  +all = {I.with(String, Shapes.has("GET", verbs), "HEAD", verbs)
    : List<&2, String>}
  Equal.trans(Bool, Shapes.has(method, R.once(all)), Shapes.has(method, all),
    Bool.or(Bool.and(Shapes.has("GET", verbs), String.eq(method, "HEAD")),
      Shapes.has(method, verbs)), once_has(all, method),
    with_has(Shapes.has("GET", verbs), "HEAD", verbs, method))

def Laws.named_once(verbs):
  once_distinct(I.with(String, Shapes.has("GET", verbs), "HEAD", verbs))
