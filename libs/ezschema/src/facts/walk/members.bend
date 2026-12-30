# A member's name as the walk passes it is what the reader reads there: a
# field's name written plainly, and a member no field names, skipped.
import Base
import ezjson@1.14.0.0/src/lex.bend as Lex
import ezjson@1.14.0.0/src/octets.bend as Octets
import ezjson@1.14.0.0/src/parse.bend as Parse
import ezjson@1.14.0.0/src/read.bend as Read
import ezjson@1.14.0.0/src/utf8.bend as Utf8
import ezjson@1.14.0.0/src/value.bend as V
import ezjson@1.14.0.0/src/facts/octets.bend as Facts
import ezjson@1.14.0.0/src/facts/octets/held.bend as Held
import ../../walk.bend as Walk
import ../../declared.bend as Declared
import ../../shape.bend as S
import ../../facts/bools.bend as Bools
import ../../facts/text.bend as Text
import ./reader.bend as R
import ./frame.bend as F
import ./words.bend as W
import ./numbers.bend as Nums
import ./texts.bend as T
import ./skip.bend as K

# --- where the blanks end ---

# whether a place was passed
def passed_it(past: Walk.Past) -> Bool:  # noqa: L001 only proofs read it
  match past:
    case Walk.Past{_, ok}:
      ok

# a token is passed by whether the octet seen is it
def ok_on(
  same: Bool,
  left: Nat,
  -words: Array<U32>,
  at: U32
) -> {passed_it(Walk.pass.on(same, left, words, at)) == same : Bool}:
  match same:
    case True{}:
      {==}
    case False{}:
      {==}

# the octet after blanks, when it is punctuation, leaves no word going on before
# them
def stops.on(  # noqa: S009 a lemma's premises
  left: Nat,
  +tree: Held.Tree,
  +at: U32,
  +want: U32,
  +some: {U32.is_eq(want, 0) == False{} : Bool},
  on: Bool,
  +e: {Walk.blank(Read.kind(Held.octet(tree, at))) == on : Bool},
  -seen: Walk.Seen,
  stood: {seen == Walk.blanks.go(left, Walk.Mark{Held.held(tree), Held.octet(tree, at), on},  # noqa: S003
    at) : Walk.Seen},
  ok: {passed_it(Walk.token.on(seen, want)) == True{} : Bool}
) -> W.Stops(R.view(tree, left, at)):
  match left on:
    case 0n _:
      Unit{}
    case 1n+left True{}:
      R.blank_delim(Read.kind(Held.octet(tree, at)), e)
    case 1n+(+left) False{}:
      +o = Held.octet(tree, at)
      +same = {Equal.trans(Bool, U32.is_eq(Walk.punct(Read.kind(o)), want),
        passed_it(Walk.pass.on(U32.is_eq(Walk.punct(Read.kind(o)), want), 1n+left, Held.held(tree), at)), True{},
        Equal.sym(Bool, passed_it(Walk.pass.on(U32.is_eq(Walk.punct(Read.kind(o)), want), 1n+left, Held.held(tree),
          at)), U32.is_eq(Walk.punct(Read.kind(o)), want),
          ok_on(U32.is_eq(Walk.punct(Read.kind(o)), want), 1n+left, Held.held(tree), at)),
        %stood : {passed_it(Walk.token.on(_, want)) == True{} : Bool}
        ok) : {U32.is_eq(Walk.punct(Read.kind(o)), want) == True{} : Bool}}
      R.punct_delim(Read.kind(o), want, same, some)

# so what stands before a token that was passed ends a word
def token_stops(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +want: U32,
  +some: {U32.is_eq(want, 0) == False{} : Bool},
  ok: {passed_it(Walk.token(Walk.Cur{Held.held(tree), left, at}, want)) == True{} : Bool}
) -> W.Stops(R.view(tree, left, at)):
  +o = Held.octet(tree, at)
  stops.on(left, tree, at, want, some, Walk.blank(Read.kind(o)), {==},
    Walk.next(Walk.Cur{Held.held(tree), left, at}),
    %Held.peek_same(tree, at) : {Walk.blanks.go(left, Walk.mark.blank(_), at)
      == Walk.blanks.go(left, Walk.Mark{Held.held(tree), o, Walk.blank(Read.kind(o))}, at) : Walk.Seen}
    {==},
    ok)

# the octet seen after blanks, at its own place, and no blank
def Rested(+tree: Held.Tree, +left0: Nat, +at0: U32, seen: Walk.Seen) -> Type:  # noqa: L001 only proofs read it
  match seen:
    case Walk.Seen{words, +l, +a, +octet}:
      {Walk.blank(Read.kind(R.seen.at(tree, l, a))) == False{} : Bool} &
      (@n: {U32.is_eq(octet, 110) == True{} : Bool} ->
        {Bool.or(Walk.blank(Read.kind(R.seen.at(tree, left0, at0))), U32.is_eq(R.seen.at(tree, left0, at0), 110))
          == True{} : Bool})

# true with anything is true
def or_true(a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a blank before them: the first octet was one
def after_blank(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +e: {Walk.blank(Read.kind(Held.octet(tree, at0))) == True{} : Bool},
  seen: Walk.Seen,
  +l1: Nat,
  +a1: U32,
  got: Rested(tree, l1, a1, seen)
) -> Rested(tree, 1n+left0, at0, seen):
  match seen:
    case Walk.Seen{words, +l, +a, +octet}:
      (no, _) = got
      (no, _n => %Equal.sym(Bool, Walk.blank(Read.kind(Held.octet(tree, at0))), True{}, e) :
          {Bool.or(_, U32.is_eq(Held.octet(tree, at0), 110)) == True{} : Bool}
        {==})

# by induction on what is left
def rest.on(
  left: Nat,
  +tree: Held.Tree,
  +at: U32,
  on: Bool,
  +e: {Walk.blank(Read.kind(Held.octet(tree, at))) == on : Bool}
) -> Rested(tree, left, at, Walk.blanks.go(left, Walk.Mark{Held.held(tree), Held.octet(tree, at), on},
  at)):
  match left on:
    case 0n _:
      ({==}, n => Empty.absurd({Bool.or(False{}, False{}) == True{} : Bool}, Bools.impossible(n)))
    case 1n+left False{}:
      (e, n => %Equal.sym(Bool, U32.is_eq(Held.octet(tree, at), 110), True{}, n) :
          {Bool.or(Walk.blank(Read.kind(Held.octet(tree, at))), _) == True{} : Bool}
        or_true(Walk.blank(Read.kind(Held.octet(tree, at)))))
    case 1n+(+left) True{}:
      %Held.peek_same(tree, U32.add(at, 1)) :
        Rested(tree, 1n+left, at, Walk.blanks.go(left, Walk.mark.blank(_), U32.add(at, 1)))
      after_blank(tree, left, at, e,
        Walk.blanks.go(left, Walk.mark.blank((Held.held(tree), Held.octet(tree, U32.add(at, 1)))), U32.add(at, 1)),
        left, U32.add(at, 1),
        rest.on(left, tree, U32.add(at, 1), Walk.blank(Read.kind(Held.octet(tree, U32.add(at, 1)))), {==}))

# where `next` stops
def rested(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32
) -> Rested(tree, left, at, Walk.next(Walk.Cur{Held.held(tree), left, at})):
  %Held.peek_same(tree, at) : Rested(tree, left, at, Walk.blanks.go(left, Walk.mark.blank(_), at))
  rest.on(left, tree, at, Walk.blank(Read.kind(Held.octet(tree, at))), {==})

# --- a word's characters ---

# the octets a text of ASCII characters is written with
def codes(want: String) -> List<&2, U32>:  # noqa: L001 only proofs read it
  match want:
    case SNil{}:
      []
    case SCon{Chr{code}, rest}:
      code <> codes(rest)

# false with anything on its right is false
def and_false(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# once a character didn't stand there, the word was not passed
def lit_lost(want: String, seen: Walk.Seen) -> {passed_it(Walk.lit.go(want, seen, False{}))  # noqa: S003
  == False{} : Bool}:
  match want seen:
    case SNil{} Walk.Seen{_, _, _, _}:
      {==}
    case SCon{Chr{_}, rest} Walk.Seen{words, left, at, _}:
      lit_lost(rest, Walk.look(Walk.step(left, words, at)))

# a plain octet is none of the four others
def plain4(
  q: Bool,
  b: Bool,
  c: Bool,
  a: Bool,
  ok: {Octets.plain(q, b, c, a) == True{} : Bool}
) -> {q == False{} : Bool} & {b == False{} : Bool} & {c == False{} : Bool} & {a == True{} : Bool}:
  match q b c a:
    case False{} False{} False{} True{}:
      ({==}, ({==}, ({==}, {==})))
    case False{} False{} False{} False{}:
      Empty.absurd({False{} == False{} : Bool} & {False{} == False{} : Bool} & {False{} == False{} : Bool}
        & {False{} == True{} : Bool}, Bools.impossible(ok))
    case False{} False{} True{} False{}:
      Empty.absurd({False{} == False{} : Bool} & {False{} == False{} : Bool} & {True{} == False{} : Bool}
        & {False{} == True{} : Bool}, Bools.impossible(ok))
    case False{} False{} True{} True{}:
      Empty.absurd({False{} == False{} : Bool} & {False{} == False{} : Bool} & {True{} == False{} : Bool}
        & {True{} == True{} : Bool}, Bools.impossible(ok))
    case False{} True{} False{} False{}:
      Empty.absurd({False{} == False{} : Bool} & {True{} == False{} : Bool} & {False{} == False{} : Bool}
        & {False{} == True{} : Bool}, Bools.impossible(ok))
    case False{} True{} False{} True{}:
      Empty.absurd({False{} == False{} : Bool} & {True{} == False{} : Bool} & {False{} == False{} : Bool}
        & {True{} == True{} : Bool}, Bools.impossible(ok))
    case False{} True{} True{} False{}:
      Empty.absurd({False{} == False{} : Bool} & {True{} == False{} : Bool} & {True{} == False{} : Bool}
        & {False{} == True{} : Bool}, Bools.impossible(ok))
    case False{} True{} True{} True{}:
      Empty.absurd({False{} == False{} : Bool} & {True{} == False{} : Bool} & {True{} == False{} : Bool}
        & {True{} == True{} : Bool}, Bools.impossible(ok))
    case True{} False{} False{} False{}:
      Empty.absurd({True{} == False{} : Bool} & {False{} == False{} : Bool} & {False{} == False{} : Bool}
        & {False{} == True{} : Bool}, Bools.impossible(ok))
    case True{} False{} False{} True{}:
      Empty.absurd({True{} == False{} : Bool} & {False{} == False{} : Bool} & {False{} == False{} : Bool}
        & {True{} == True{} : Bool}, Bools.impossible(ok))
    case True{} False{} True{} False{}:
      Empty.absurd({True{} == False{} : Bool} & {False{} == False{} : Bool} & {True{} == False{} : Bool}
        & {False{} == True{} : Bool}, Bools.impossible(ok))
    case True{} False{} True{} True{}:
      Empty.absurd({True{} == False{} : Bool} & {False{} == False{} : Bool} & {True{} == False{} : Bool}
        & {True{} == True{} : Bool}, Bools.impossible(ok))
    case True{} True{} False{} False{}:
      Empty.absurd({True{} == False{} : Bool} & {True{} == False{} : Bool} & {False{} == False{} : Bool}
        & {False{} == True{} : Bool}, Bools.impossible(ok))
    case True{} True{} False{} True{}:
      Empty.absurd({True{} == False{} : Bool} & {True{} == False{} : Bool} & {False{} == False{} : Bool}
        & {True{} == True{} : Bool}, Bools.impossible(ok))
    case True{} True{} True{} False{}:
      Empty.absurd({True{} == False{} : Bool} & {True{} == False{} : Bool} & {True{} == False{} : Bool}
        & {False{} == True{} : Bool}, Bools.impossible(ok))
    case True{} True{} True{} True{}:
      Empty.absurd({True{} == False{} : Bool} & {True{} == False{} : Bool} & {True{} == False{} : Bool}
        & {True{} == True{} : Bool}, Bools.impossible(ok))

# what the walk has passed when a word's characters stood at a place
def Worded(+tree: Held.Tree, +left: Nat, +at: U32, +want: String, past: Walk.Past) -> Type:  # noqa: L001
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, +ok}:
      {words == Held.held(tree) : Array<U32>} &
      (@n: {ok == True{} : Bool} ->
        {R.view(tree, left, at) == List.append(&2, U32, codes(want), R.view(tree, l, a)) : List<&2, U32>} &
        Facts.Plain(codes(want)))

# a run that was lost says nothing
def lit_false(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +want: String,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  ok: Bool,
  is_false: {ok == False{} : Bool},
  same: {words == Held.held(tree) : Array<U32>}
) -> Worded(tree, left, at, want, Walk.Past{Walk.Cur{words, l, a}, ok}):
  (same, n => Empty.absurd(
    {R.view(tree, left, at) == List.append(&2, U32, codes(want), R.view(tree, l, a)) : List<&2, U32>}
      & Facts.Plain(codes(want)),
    Bools.impossible(Equal.trans(Bool, False{}, ok, True{}, Equal.sym(Bool, ok, False{}, is_false), n))))

# a word already lost stays lost, wherever it is looked for
def lit.dead(
  rest: String,
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +want: String,
  +left: Nat,
  +at: U32
) -> Worded(tree, left0, at0, want,
    Walk.lit.go(rest, Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)}, False{})):
  match rest:
    case SNil{}:
      lit_false(tree, left0, at0, want, Held.held(tree), left, at, False{}, {==}, {==})
    case SCon{Chr{+code}, +more}:
      match left:
        case 0n:
          lit.dead(more, tree, left0, at0, want, 0n, at)
        case 1n+(+l):
          %Equal.sym(Walk.Seen, Walk.look.in(l, Held.held(tree), U32.add(at, 1)),
              Walk.Seen{Held.held(tree), l, U32.add(at, 1), R.seen.at(tree, l, U32.add(at, 1))},
              Nums.looked(tree, l, U32.add(at, 1))) :
            Worded(tree, left0, at0, want, Walk.lit.go(more, _, False{}))
          lit.dead(more, tree, left0, at0, want, l, U32.add(at, 1))

# the two accounts, of the first character and of the rest, as one
def lit.join(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +code: U32,
  +rest: String,
  +l: Nat,
  +a: U32,
  here: {U32.is_eq(Held.octet(tree, at), code) == True{} : Bool},
  got: {R.view(tree, left, U32.add(at, 1)) == List.append(&2, U32, codes(rest),  # noqa: S003
    R.view(tree, l, a)) : List<&2, U32>} &



    Facts.Plain(codes(rest)),
  facts: {U32.is_eq(Held.octet(tree, at), 34) == False{} : Bool} &{U32.is_eq(Held.octet(tree, at), 92)
    == False{} : Bool} &{U32.is_lt(Held.octet(tree, at), 32)
      == False{} : Bool} &{U32.is_lt(Held.octet(tree, at), 128)
    == True{} : Bool}
) -> {R.view(tree, 1n+left, at) == List.append(&2, U32, code <> codes(rest),
  R.view(tree, l, a)) : List<&2, U32>} &
    Facts.Plain(code <> codes(rest)):
  (view, plain) = got
  (quote, p1) = facts
  (back, p2) = p1
  (ctrl, low) = p2
  +o = Held.octet(tree, at)
  +one = {Text.number_equal(o, code, here) : {o == code : U32}}
  (
    %one : {R.view(tree, 1n+left, at) == List.append(&2, U32, _ <> codes(rest), R.view(tree, l, a))
      : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, xs => o <> xs, R.view(tree, left, U32.add(at, 1)),
      List.append(&2, U32, codes(rest), R.view(tree, l, a)), view),
    %one : {U32.is_eq(_, 34) == False{} : Bool} & {U32.is_eq(_, 92) == False{} : Bool} &
      {U32.is_lt(_, 32) == False{} : Bool} & {U32.is_lt(_, 128) == True{} : Bool} & Facts.Plain(codes(rest))
    (quote, (back, (ctrl, (low, plain))))
  )

# one more character before those that stood there
def lit.more(  # noqa: S009 a lemma's premises
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +code: U32,
  +rest: String,
  here: {U32.is_eq(Held.octet(tree, at), code) == True{} : Bool},
  so: {Walk.plain(Held.octet(tree, at)) == True{} : Bool},
  past: Walk.Past,
  got: Worded(tree, left, U32.add(at, 1), rest, past)
) -> Worded(tree, 1n+left, at, SCon{Chr{code}, rest}, past):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, +ok}:
      (same, more) = got
      +o = Held.octet(tree, at)
      (same, n => lit.join(tree, left, at, code, rest, l, a, here, more(n),
        plain4(U32.is_eq(o, 34), U32.is_eq(o, 92), U32.is_lt(o, 32), U32.is_lt(o, 128), so)))

# by whether the octet is the character, and a plain one
def lit.step(  # noqa: S009,S010 a lemma's premises
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +code: U32,
  +rest: String,
  hit: Bool,
  so: Bool,
  e1: {U32.is_eq(Held.octet(tree, at), code) == hit : Bool},
  e2: {Walk.plain(Held.octet(tree, at)) == so : Bool},
  ih: Worded(tree, left, U32.add(at, 1), rest, Walk.lit.go(rest,  # noqa: S003
    Walk.Seen{Held.held(tree), left, U32.add(at, 1), R.seen.at(tree, left, U32.add(at, 1))}, True{}))
) -> Worded(tree, 1n+left, at, SCon{Chr{code}, rest},
    Walk.lit.go(rest, Walk.look(Walk.step(1n+left, Held.held(tree), at)), Bool.and(hit, so))):
  match hit so:
    case True{} True{}:
      %Equal.sym(Walk.Seen, Walk.look.in(left, Held.held(tree), U32.add(at, 1)),
          Walk.Seen{Held.held(tree), left, U32.add(at, 1), R.seen.at(tree, left, U32.add(at, 1))},
          Nums.looked(tree, left, U32.add(at, 1))) :
        Worded(tree, 1n+left, at, SCon{Chr{code}, rest}, Walk.lit.go(rest, _, Bool.and(True{}, True{})))
      lit.more(tree, left, at, code, rest, e1, e2,
        Walk.lit.go(rest, Walk.Seen{Held.held(tree), left, U32.add(at, 1), R.seen.at(tree, left, U32.add(at, 1))},
          True{}),
        ih)
    case True{} False{}:
      %Equal.sym(Walk.Seen, Walk.look.in(left, Held.held(tree), U32.add(at, 1)),
          Walk.Seen{Held.held(tree), left, U32.add(at, 1), R.seen.at(tree, left, U32.add(at, 1))},
          Nums.looked(tree, left, U32.add(at, 1))) :
        Worded(tree, 1n+left, at, SCon{Chr{code}, rest}, Walk.lit.go(rest, _, Bool.and(True{}, False{})))
      lit.dead(rest, tree, 1n+left, at, SCon{Chr{code}, rest}, left, U32.add(at, 1))
    case False{} True{}:
      %Equal.sym(Walk.Seen, Walk.look.in(left, Held.held(tree), U32.add(at, 1)),
          Walk.Seen{Held.held(tree), left, U32.add(at, 1), R.seen.at(tree, left, U32.add(at, 1))},
          Nums.looked(tree, left, U32.add(at, 1))) :
        Worded(tree, 1n+left, at, SCon{Chr{code}, rest}, Walk.lit.go(rest, _, Bool.and(False{}, True{})))
      lit.dead(rest, tree, 1n+left, at, SCon{Chr{code}, rest}, left, U32.add(at, 1))
    case False{} False{}:
      %Equal.sym(Walk.Seen, Walk.look.in(left, Held.held(tree), U32.add(at, 1)),
          Walk.Seen{Held.held(tree), left, U32.add(at, 1), R.seen.at(tree, left, U32.add(at, 1))},
          Nums.looked(tree, left, U32.add(at, 1))) :
        Worded(tree, 1n+left, at, SCon{Chr{code}, rest}, Walk.lit.go(rest, _, Bool.and(False{}, False{})))
      lit.dead(rest, tree, 1n+left, at, SCon{Chr{code}, rest}, left, U32.add(at, 1))

# one character, by whether an octet stands here
def lit.one(
  +tree: Held.Tree,
  left: Nat,
  +at: U32,
  +code: U32,
  +rest: String,
  ih: @+l: Nat -> @+a: U32 -> Worded(tree, l, a, rest, Walk.lit.go(rest,  # noqa: S003
    Walk.Seen{Held.held(tree), l, a, R.seen.at(tree, l, a)}, True{}))
) -> Worded(tree, left, at, SCon{Chr{code}, rest},
    Walk.lit.go(SCon{Chr{code}, rest}, Walk.Seen{Held.held(tree), left, at,
      R.seen.at(tree, left, at)}, True{})):
  match left:
    case 0n:
      %Equal.sym(Bool, Bool.and(U32.is_eq(0, code), Walk.plain(0)), False{}, and_false(U32.is_eq(0, code))) :
        Worded(tree, 0n, at, SCon{Chr{code}, rest},
          Walk.lit.go(rest, Walk.Seen{Held.held(tree), 0n, at, 0}, _))
      lit.dead(rest, tree, 0n, at, SCon{Chr{code}, rest}, 0n, at)
    case 1n+(+l0):
      +o = Held.octet(tree, at)
      lit.step(tree, l0, at, code, rest, U32.is_eq(o, code), Walk.plain(o), {==}, {==}, ih(l0, U32.add(at, 1)))

# the characters from here, by induction on the word
def lit.on(
  want: String,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32
) -> Worded(tree, left, at, want,
    Walk.lit.go(want, Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)}, True{})):
  match want:
    case SNil{}:
      ({==}, _n => ({==}, Unit{}))
    case SCon{Chr{+code}, +rest}:
      lit.one(tree, left, at, code, rest, l => a => lit.on(rest, tree, l, a))

# --- where the reader is between the members of an object ---

# the members read so far, as the reader keeps them: none before the first
def base(first: Bool, pairs: V.Json) -> V.Json:  # noqa: L001 only proofs read it
  match first:
    case True{}:
      V.JNil{}
    case False{}:
      pairs

# past a member, or in an object that was just opened
def between_members(first: Bool, pairs: V.Json, more: List<&2, Parse.Frame>) -> Read.Read:  # noqa: L001
  match first:
    case True{}:
      Read.idle(Read.Open{Parse.FObj{V.JNil{}, "", Parse.SKey{}}}, more)
    case False{}:
      Read.idle(Read.Open{Parse.FObj{pairs, "", Parse.SComma{}}}, more)

# what is open there
def obj_top(first: Bool, pairs: V.Json) -> Read.Top:  # noqa: L001 only proofs read it
  match first:
    case True{}:
      Read.Open{Parse.FObj{V.JNil{}, "", Parse.SKey{}}}
    case False{}:
      Read.Open{Parse.FObj{pairs, "", Parse.SComma{}}}

# where a name has to stand
def key_top(pairs: V.Json) -> Read.Top:  # noqa: L001 only proofs read it
  Read.Open{Parse.FObj{pairs, "", Parse.SKey{}}}

# where the value of a member has to stand
def value_state(pairs: V.Json, name: String, more: List<&2, Parse.Frame>) -> Read.Read:  # noqa: L001
  Read.idle(F.top.of(F.Member{pairs, name}), more)

# --- a field's name ---

# one more plain character before a word's
def both.more(
  +code: U32,
  +rest: String,
  quote: {U32.is_eq(code, 34) == False{} : Bool},
  back: {U32.is_eq(code, 92) == False{} : Bool},
  ctrl: {U32.is_lt(code, 32) == False{} : Bool},
  +low: {U32.is_lt(code, 128) == True{} : Bool},
  got: Facts.Plain(codes(rest)) & {Utf8.text(codes(rest)) == rest : String}
) -> Facts.Plain(code <> codes(rest)) & {Utf8.text(code <> codes(rest))
  == SCon{Chr{code}, rest} : String}:
  (others, named) = got
  (
    (quote, (back, (ctrl, (low, others)))),
    Equal.trans(String, Utf8.text(code <> codes(rest)), SCon{Chr{code}, Utf8.text(codes(rest))},
      SCon{Chr{code}, rest},
      Facts.text_ascii(code, codes(rest), Equal.sym(Bool, U32.is_lt(code, 128), True{}, low)),
      Equal.cong(String, String, t => SCon{Chr{code}, t}, Utf8.text(codes(rest)), rest, named))
  )

# a plain word's text is the word
def codes_text(  # noqa: L001 only proofs read it
  want: String,
  plain: Facts.Plain(codes(want))
) -> Facts.Plain(codes(want)) & {Utf8.text(codes(want)) == want : String}:
  match want:
    case SNil{}:
      (Unit{}, {==})
    case SCon{Chr{+code}, +rest}:
      (quote, p1) = plain
      (back, p2) = p1
      (ctrl, p3) = p2
      (low, others) = p3
      both.more(code, rest, quote, back, ctrl, low, codes_text(rest, others))

# by whether the name was met
def Met(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +name: String,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +l: Nat,
  +a: U32,
  hit: Bool
) -> Type:
  match hit:
    case True{}:
      {R.over(rd0, R.view(tree, left0, at0)) == R.over(value_state(pairs, name, more), R.view(tree, l, a))
        : Maybe<&2, V.Json>}
    case False{}:
      {l == left0 : Nat} & {a == at0 : U32}

# where the reading is after a try at a field's name
def Tried(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +name: String,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  got: Walk.Try
) -> Type:
  match got:
    case Walk.Try{Walk.Cur{words, +l, +a}, hit}:
      {words == Held.held(tree) : Array<U32>} & Met(tree, left0, at0, name, rd0, pairs, more, l, a, hit)

# back where the member started
def tried_back(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +name: String,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  same: {words == Held.held(tree) : Array<U32>}
) -> Tried(tree, left0, at0, name, rd0, pairs, more,
  Walk.try.back(False{}, Walk.Cur{words, l, a}, left0, at0)):
  (same, ({==}, {==}))

# the colon after the name
def try_colon(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +name: String,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +l: Nat,
  +a: U32,
  +before: {R.over(rd0, R.view(tree, left0, at0)) == R.over(  # noqa: S003
    Read.idle(Read.Open{Parse.FObj{pairs, name, Parse.SColon{}}}, more),
      R.view(tree, l, a)) : Maybe<&2, V.Json>},
  past: Walk.Past,
  tokened: R.Tokened(tree, l, a, Read.Open{Parse.FObj{pairs, name, Parse.SColon{}}}, more, 5, past)
) -> Tried(tree, left0, at0, name, rd0, pairs, more, Walk.try.colon(past, left0, at0)):
  match past:
    case Walk.Past{Walk.Cur{words, +l2, +a2}, True{}}:
      (same, eq) = tokened
      (same, Equal.trans(Maybe<&2, V.Json>, R.over(rd0, R.view(tree, left0, at0)),
        R.over(Read.idle(Read.Open{Parse.FObj{pairs, name, Parse.SColon{}}}, more), R.view(tree, l, a)),
        R.over(value_state(pairs, name, more), R.view(tree, l2, a2)), before, eq))
    case Walk.Past{Walk.Cur{words, +l2, +a2}, False{}}:
      (same, _) = tokened
      (same, ({==}, {==}))

# the closing quote, once the name's characters stood there
def try_quote(  # noqa: L001,S009,S010 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +name: String,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +l: Nat,
  +ax: U32,
  +before: {R.over(rd0, R.view(tree, left0, at0)) == R.over(T.opened(key_top(pairs), more),  # noqa: S003
    List.append(&2, U32, codes(name), R.view(tree, l, ax))) : Maybe<&2, V.Json>},
  quote: Bool,
  +e: {U32.is_eq(R.seen.at(tree, l, ax), 34) == quote : Bool},
  both: Facts.Plain(codes(name)) & {Utf8.text(codes(name)) == name : String}
) -> Tried(tree, left0, at0, name, rd0, pairs, more,
    Walk.try.quote(quote, Walk.step(l, Held.held(tree), ax), left0, at0)):
  match l quote:
    case 0n False{}:
      ({==}, ({==}, {==}))
    case 1n+_ False{}:
      ({==}, ({==}, {==}))
    case 0n True{}:
      Empty.absurd(Tried(tree, left0, at0, name, rd0, pairs, more,
          Walk.try.quote(True{}, Walk.step(0n, Held.held(tree), ax), left0, at0)),
        Bools.impossible(e))
    case 1n+(+l3) True{}:
      (plain, spelt) = both
      +o = Held.octet(tree, ax)
      +after = R.view(tree, l3, U32.add(ax, 1))
      +closed = {T.quoted(tree, key_top(pairs), more, codes(name), plain, l3, ax, o,
          Equal.sym(Bool, U32.is_eq(o, 34), True{}, e))
        : {R.over(T.opened(key_top(pairs), more), List.append(&2, U32, codes(name), o <> after))
          == R.over(Read.put.str(Utf8.text(codes(name)), key_top(pairs), more), after) : Maybe<&2, V.Json>}}
      +named = {Equal.trans(Maybe<&2, V.Json>, R.over(rd0, R.view(tree, left0, at0)),
          R.over(T.opened(key_top(pairs), more), List.append(&2, U32, codes(name), o <> after)),
          R.over(Read.put.str(name, key_top(pairs), more), after), before,
          %spelt :
            {R.over(T.opened(key_top(pairs), more), List.append(&2, U32, codes(name), o <> after))
              == R.over(Read.put.str(_, key_top(pairs), more), after) : Maybe<&2, V.Json>}
          closed)
        : {R.over(rd0, R.view(tree, left0, at0))
          == R.over(Read.idle(Read.Open{Parse.FObj{pairs, name, Parse.SColon{}}}, more), after)
          : Maybe<&2, V.Json>}}
      try_colon(tree, left0, at0, name, rd0, pairs, more, l3, U32.add(ax, 1), named,
        Walk.token(Walk.Cur{Held.held(tree), l3, U32.add(ax, 1)}, 5),
        R.token_ok(tree, l3, U32.add(ax, 1), Read.Open{Parse.FObj{pairs, name, Parse.SColon{}}}, more, 5, {==}))

# no quote is looked at once the name wasn't there
def try_quote_no(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +name: String,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +l: Nat,
  +a: U32
) -> Tried(tree, left0, at0, name, rd0, pairs, more,
    Walk.try.quote(False{}, Walk.step(l, Held.held(tree), a), left0, at0)):
  match l:
    case 0n:
      ({==}, ({==}, {==}))
    case 1n+_:
      ({==}, ({==}, {==}))

# the name was there
def try_yes(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +name: String,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +from: Nat,
  +place: U32,
  +before: {R.over(rd0, R.view(tree, left0, at0)) == R.over(T.opened(key_top(pairs), more),  # noqa: S003
    R.view(tree, from, place)) : Maybe<&2, V.Json>},
  +l: Nat,
  +a: U32,
  got: {R.view(tree, from, place) == List.append(&2, U32, codes(name), R.view(tree, l, a)) : List<&2,
    U32>} &
    Facts.Plain(codes(name))
) -> Tried(tree, left0, at0, name, rd0, pairs, more,
    Walk.try.quote(U32.is_eq(R.seen.at(tree, l, a), 34), Walk.step(l, Held.held(tree), a), left0,
      at0)):
  (view, plain) = got
  +there = {Equal.trans(Maybe<&2, V.Json>, R.over(rd0, R.view(tree, left0, at0)),
      R.over(T.opened(key_top(pairs), more), R.view(tree, from, place)),
      R.over(T.opened(key_top(pairs), more), List.append(&2, U32, codes(name), R.view(tree, l, a))), before,
      Equal.cong(List<&2, U32>, Maybe<&2, V.Json>, xs => R.over(T.opened(key_top(pairs), more), xs),
        R.view(tree, from, place), List.append(&2, U32, codes(name), R.view(tree, l, a)), view))
    : {R.over(rd0, R.view(tree, left0, at0))
      == R.over(T.opened(key_top(pairs), more), List.append(&2, U32, codes(name), R.view(tree, l, a)))
      : Maybe<&2, V.Json>}}
  try_quote(tree, left0, at0, name, rd0, pairs, more, l, a, there,
    U32.is_eq(R.seen.at(tree, l, a), 34), {==}, codes_text(name, plain))

# by whether they did
def try_ok(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +name: String,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +from: Nat,
  +place: U32,
  +before: {R.over(rd0, R.view(tree, left0, at0)) == R.over(T.opened(key_top(pairs), more),  # noqa: S003
    R.view(tree, from, place)) : Maybe<&2, V.Json>},
  +l: Nat,
  +a: U32,
  ok: Bool,
  got: @n: {ok == True{} : Bool} ->{R.view(tree, from, place)
    == List.append(&2, U32, codes(name), R.view(tree, l, a)) : List<&2, U32>} &
      Facts.Plain(codes(name))
) -> Tried(tree, left0, at0, name, rd0, pairs, more,
    Walk.try.quote(Bool.and(ok, U32.is_eq(R.seen.at(tree, l, a), 34)),
      Walk.step(l, Held.held(tree), a), left0,
      at0)):
  match ok:
    case False{}:
      try_quote_no(tree, left0, at0, name, rd0, pairs, more, l, a)
    case True{}:
      try_yes(tree, left0, at0, name, rd0, pairs, more, from, place, before, l, a, got({==}))

# what follows the name, by whether its characters stood there
def try_close(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +name: String,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +from: Nat,
  +place: U32,
  +before: {R.over(rd0, R.view(tree, left0, at0)) == R.over(T.opened(key_top(pairs), more),  # noqa: S003
    R.view(tree, from, place)) : Maybe<&2, V.Json>},
  past: Walk.Past,
  got: Worded(tree, from, place, name, past)
) -> Tried(tree, left0, at0, name, rd0, pairs, more, Walk.try.lit(past, left0, at0)):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, +ok}:
      (same, more_) = got
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Tried(tree, left0, at0, name, rd0, pairs, more, Walk.try.close(Walk.look.in(l, _, a), ok, left0, at0))
      %Equal.sym(Walk.Seen, Walk.look.in(l, Held.held(tree), a),
          Walk.Seen{Held.held(tree), l, a, R.seen.at(tree, l, a)}, Nums.looked(tree, l, a)) :
        Tried(tree, left0, at0, name, rd0, pairs, more, Walk.try.close(_, ok, left0, at0))
      try_ok(tree, left0, at0, name, rd0, pairs, more, from, place, before, l, a, ok, more_)

# the name, after the member's quote
def try_name(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +name: String,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +before: {R.over(rd0, R.view(tree, left0, at0)) == R.over(Read.idle(key_top(pairs), more),  # noqa: S003
    R.view(tree, left, at)) : Maybe<&2, V.Json>},
  past: Walk.Past,
  tokened: R.Tokened(tree, left, at, key_top(pairs), more, 7, past)
) -> Tried(tree, left0, at0, name, rd0, pairs, more, Walk.try.name(past, name, left0, at0)):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (+same, eq) = tokened
      +here = {Equal.trans(Maybe<&2, V.Json>, R.over(rd0, R.view(tree, left0, at0)),
          R.over(Read.idle(key_top(pairs), more), R.view(tree, left, at)),
          R.over(T.opened(key_top(pairs), more), R.view(tree, l, a)), before, eq)
        : {R.over(rd0, R.view(tree, left0, at0)) == R.over(T.opened(key_top(pairs), more), R.view(tree, l, a))
          : Maybe<&2, V.Json>}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Tried(tree, left0, at0, name, rd0, pairs, more,
          Walk.try.lit(Walk.lit.go(name, Walk.look.in(l, _, a), True{}), left0, at0))
      %Equal.sym(Walk.Seen, Walk.look.in(l, Held.held(tree), a),
          Walk.Seen{Held.held(tree), l, a, R.seen.at(tree, l, a)}, Nums.looked(tree, l, a)) :
        Tried(tree, left0, at0, name, rd0, pairs, more,
          Walk.try.lit(Walk.lit.go(name, _, True{}), left0, at0))
      try_close(tree, left0, at0, name, rd0, pairs, more, l, a, here,
        Walk.lit.go(name, Walk.Seen{Held.held(tree), l, a, R.seen.at(tree, l, a)}, True{}),
        lit.on(name, tree, l, a))
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, _) = tokened
      (same, ({==}, {==}))

# the first member's name, from where the object was opened
def try_first(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +name: String,
  +more: List<&2, Parse.Frame>
) -> Tried(tree, left, at, name, between_members(True{}, V.JNil{}, more), V.JNil{}, more,
    Walk.try.member(True{}, name, Walk.Cur{Held.held(tree), left, at})):
  try_name(tree, left, at, name, between_members(True{}, V.JNil{}, more), V.JNil{}, more, left, at, {==},
    Walk.token(Walk.Cur{Held.held(tree), left, at}, 7),
    R.token_ok(tree, left, at, key_top(V.JNil{}), more, 7, {==}))

# a later member's: its comma first
def try_sep(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +name: String,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  past: Walk.Past,
  tokened: R.Tokened(tree, left, at, Read.Open{Parse.FObj{pairs, "", Parse.SComma{}}}, more, 6, past)
) -> Tried(tree, left, at, name, between_members(False{}, pairs, more), pairs, more,
    Walk.try.sep(past, name, left, at)):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (+same, eq) = tokened
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Tried(tree, left, at, name, between_members(False{}, pairs, more), pairs, more,
          Walk.try.name(Walk.token(Walk.Cur{_, l, a}, 7), name, left, at))
      try_name(tree, left, at, name, between_members(False{}, pairs, more), pairs, more, l, a, eq,
        Walk.token(Walk.Cur{Held.held(tree), l, a}, 7),
        R.token_ok(tree, l, a, key_top(pairs), more, 7, {==}))
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, _) = tokened
      (same, ({==}, {==}))

# a try at a field's name, wherever the reading stands among the members
def try_member(  # noqa: L001 only proofs read it
  first: Bool,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +name: String,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>
) -> Tried(tree, left, at, name, between_members(first, pairs, more), base(first, pairs), more,
    Walk.try.member(first, name, Walk.Cur{Held.held(tree), left, at})):
  match first:
    case True{}:
      try_first(tree, left, at, name, more)
    case False{}:
      try_sep(tree, left, at, name, pairs, more, Walk.token(Walk.Cur{Held.held(tree), left, at}, 6),
        R.token_ok(tree, left, at, Read.Open{Parse.FObj{pairs, "", Parse.SComma{}}}, more, 6, {==}))

# --- a member no field names ---

# by whether it was skipped
def Took(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +names: List<&2, String>,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +l: Nat,
  +a: U32,
  ok: Bool
) -> Type:
  match ok:
    case True{}:
      &key: String -> &val: V.Json -> {Declared.has(key, names) == False{} : Bool} &
        {R.over(rd0, R.view(tree, left0, at0))
          == R.over(between_members(False{}, V.JPair{key, val, pairs}, more), R.view(tree, l, a))
          : Maybe<&2, V.Json>}
    case False{}:
      {l == left0 : Nat} & {a == at0 : U32}

# past a skipped member, or back where it started
def Skipped(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +names: List<&2, String>,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  got: Walk.Skipped
) -> Type:
  match got:
    case Walk.Skipped{Walk.Cur{words, +l, +a}, ok}:
      {words == Held.held(tree) : Array<U32>} & Took(tree, left0, at0, names, rd0, pairs, more, l, a, ok)

# back where the member started
def skip_back(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +names: List<&2, String>,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  same: {words == Held.held(tree) : Array<U32>}
) -> Skipped(tree, left0, at0, names, rd0, pairs, more,
  Walk.skip.back(Walk.Cur{words, l, a}, left0, at0)):
  (same, ({==}, {==}))

# after the value
def skip_done(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +names: List<&2, String>,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +key: String,
  +unknown: {Declared.has(key, names) == False{} : Bool},
  +from: Nat,
  +place: U32,
  +before: {R.over(rd0, R.view(tree, left0, at0)) == R.over(value_state(pairs, key, more),  # noqa: S003
    R.view(tree, from, place)) : Maybe<&2, V.Json>},
  past: Walk.Past,
  got: K.Skips(tree, F.Member{pairs, key}, more, F.Going{F.MIdle{}, [], F.Top{}},
    R.over(value_state(pairs, key, more), R.view(tree, from, place)), past)
) -> Skipped(tree, left0, at0, names, rd0, pairs, more, Walk.skip.done(past, left0, at0)):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (same, took) = got
      (_, placed) = took
      (+val, eq) = placed
      (same, (key, (val, (unknown, Equal.trans(Maybe<&2, V.Json>, R.over(rd0, R.view(tree, left0, at0)),
        R.over(value_state(pairs, key, more), R.view(tree, from, place)),
        R.over(between_members(False{}, V.JPair{key, val, pairs}, more), R.view(tree, l, a)), before, eq)))))
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, _) = got
      (same, ({==}, {==}))

# the value, after the colon
def skip_colon(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +names: List<&2, String>,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +key: String,
  +unknown: {Declared.has(key, names) == False{} : Bool},
  +from: Nat,
  +place: U32,
  +before: {R.over(rd0, R.view(tree, left0, at0))  # noqa: S003
    == R.over(Read.idle(Read.Open{Parse.FObj{pairs, key, Parse.SColon{}}},



    more), R.view(tree, from, place)) : Maybe<&2, V.Json>},
  past: Walk.Past,
  tokened: R.Tokened(tree, from, place, Read.Open{Parse.FObj{pairs, key, Parse.SColon{}}}, more, 5,
    past)
) -> Skipped(tree, left0, at0, names, rd0, pairs, more, Walk.skip.colon(past, left0, at0)):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (+same, eq) = tokened
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Skipped(tree, left0, at0, names, rd0, pairs, more,
          Walk.skip.done(Walk.skip.value(Walk.Cur{_, l, a}), left0, at0))
      skip_done(tree, left0, at0, names, rd0, pairs, more, key, unknown, l, a,
        Equal.trans(Maybe<&2, V.Json>, R.over(rd0, R.view(tree, left0, at0)),
          R.over(Read.idle(Read.Open{Parse.FObj{pairs, key, Parse.SColon{}}}, more), R.view(tree, from, place)),
          R.over(value_state(pairs, key, more), R.view(tree, l, a)), before, eq),
        Walk.skip.value(Walk.Cur{Held.held(tree), l, a}),
        K.value(tree, F.Member{pairs, key}, more, l, a))
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, _) = tokened
      (same, ({==}, {==}))

# a member of a field's name is not skipped
def skip_known(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +names: List<&2, String>,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +key: String,
  +from: Nat,
  +place: U32,
  +before: {R.over(rd0, R.view(tree, left0, at0))  # noqa: S003
    == R.over(Read.idle(Read.Open{Parse.FObj{pairs, key, Parse.SColon{}}},



    more), R.view(tree, from, place)) : Maybe<&2, V.Json>},
  known: Bool,
  +e: {Declared.has(key, names) == known : Bool}
) -> Skipped(tree, left0, at0, names, rd0, pairs, more,
    Walk.skip.known(known, Walk.Cur{Held.held(tree), from, place}, left0, at0)):
  match known:
    case True{}:
      ({==}, ({==}, {==}))
    case False{}:
      skip_colon(tree, left0, at0, names, rd0, pairs, more, key, e, from, place, before,
        Walk.token(Walk.Cur{Held.held(tree), from, place}, 5),
        R.token_ok(tree, from, place, Read.Open{Parse.FObj{pairs, key, Parse.SColon{}}}, more, 5, {==}))

# after the name
def skip_key(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +names: List<&2, String>,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +from: Nat,
  +place: U32,
  +before: {R.over(rd0, R.view(tree, left0, at0)) == R.over(Read.idle(key_top(pairs), more),  # noqa: S003
    R.view(tree, from, place)) : Maybe<&2, V.Json>},
  out: Walk.Out<String>,
  got: T.Texted(tree, key_top(pairs), more, R.over(Read.idle(key_top(pairs), more),
    R.view(tree, from, place)), out)
) -> Skipped(tree, left0, at0, names, rd0, pairs, more, Walk.skip.key(out, names, left0, at0)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+key}}:
      (+same, eq) = got
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Skipped(tree, left0, at0, names, rd0, pairs, more,
          Walk.skip.known(Declared.has(key, names), Walk.Cur{_, l, a}, left0, at0))
      skip_known(tree, left0, at0, names, rd0, pairs, more, key, l, a,
        Equal.trans(Maybe<&2, V.Json>, R.over(rd0, R.view(tree, left0, at0)),
          R.over(Read.idle(key_top(pairs), more), R.view(tree, from, place)),
          R.over(Read.put.str(key, key_top(pairs), more), R.view(tree, l, a)), before, eq),
        Declared.has(key, names), {==})
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      (same, _) = got
      (same, ({==}, {==}))

# the name, after the comma that a later member needs
def skip_name(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +names: List<&2, String>,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +from: Nat,
  +place: U32,
  +before: {R.over(rd0, R.view(tree, left0, at0)) == R.over(Read.idle(key_top(pairs), more),  # noqa: S003
    R.view(tree, from, place)) : Maybe<&2, V.Json>}
) -> Skipped(tree, left0, at0, names, rd0, pairs, more,
    Walk.skip.name(Walk.Past{Walk.Cur{Held.held(tree), from, place}, True{}}, names, left0, at0)):
  skip_key(tree, left0, at0, names, rd0, pairs, more, from, place, before,
    Walk.text(Walk.Cur{Held.held(tree), from, place}),
    T.text(tree, from, place, key_top(pairs), more, {==}))

# a later member's comma
def skip_comma(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +names: List<&2, String>,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  past: Walk.Past,
  tokened: R.Tokened(tree, left, at, Read.Open{Parse.FObj{pairs, "", Parse.SComma{}}}, more, 6, past)
) -> Skipped(tree, left, at, names, between_members(False{}, pairs, more), pairs, more,
    Walk.skip.name(past, names, left, at)):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (+same, eq) = tokened
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Skipped(tree, left, at, names, between_members(False{}, pairs, more), pairs, more,
          Walk.skip.key(Walk.text(Walk.Cur{_, l, a}), names, left, at))
      skip_name(tree, left, at, names, between_members(False{}, pairs, more), pairs, more, l, a, eq)
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, _) = tokened
      (same, ({==}, {==}))

# past the next member, when no field of the record has its name
def skip_member(  # noqa: L001 only proofs read it
  skips: Bool,
  first: Bool,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +record: S.Shape,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>
) -> Skipped(tree, left, at, Declared.names(record), between_members(first, pairs, more),
  base(first, pairs), more,
    Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})):
  match skips first:
    case False{} _:
      ({==}, ({==}, {==}))
    case True{} True{}:
      skip_name(tree, left, at, Declared.names(record), between_members(True{}, pairs, more), V.JNil{}, more, left, at,
        {==})
    case True{} False{}:
      skip_comma(tree, left, at, Declared.names(record), pairs, more,
        Walk.token(Walk.Cur{Held.held(tree), left, at}, 6),
        R.token_ok(tree, left, at, Read.Open{Parse.FObj{pairs, "", Parse.SComma{}}}, more, 6, {==}))

# --- what ends a word, seen from before the blanks ---

# what stands after a word, where an octet was seen
def Ends(+tree: Held.Tree, seen: Walk.Seen) -> Type:  # noqa: L001 only proofs read it
  match seen:
    case Walk.Seen{words, +l, +a, octet}:
      W.Stops(R.view(tree, l, a))

# blanks before what ends a word end it too
def stops_back.on(
  left: Nat,
  +tree: Held.Tree,
  +at: U32,
  on: Bool,
  +e: {Walk.blank(Read.kind(Held.octet(tree, at))) == on : Bool},
  ends: Ends(tree, Walk.blanks.go(left, Walk.Mark{Held.held(tree), Held.octet(tree, at), on}, at))
) -> W.Stops(R.view(tree, left, at)):
  match left on:
    case 0n _:
      Unit{}
    case 1n+_ True{}:
      R.blank_delim(Read.kind(Held.octet(tree, at)), e)
    case 1n+_ False{}:
      ends

# the same, of the octet as the words give it
def stops_read(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  -got: Array<U32> & U32,
  same: {(Held.held(tree), Held.octet(tree, at)) == got : Array<U32> & U32},
  ends: Ends(tree, Walk.blanks.go(left, Walk.mark.blank(got), at))
) -> W.Stops(R.view(tree, left, at)):
  +o = Held.octet(tree, at)
  stops_back.on(left, tree, at, Walk.blank(Read.kind(o)), {==},
    %Equal.sym(Array<U32> & U32, (Held.held(tree), o), got, same) :
      Ends(tree, Walk.blanks.go(left, Walk.mark.blank(_), at))
    ends)

# from where `next` stopped
def stops_back(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  ends: Ends(tree, Walk.next(Walk.Cur{Held.held(tree), left, at}))
) -> W.Stops(R.view(tree, left, at)):
  stops_read(tree, left, at, Octets.peek(Held.held(tree), at), Held.peek_same(tree, at), ends)

# --- whether a comma stood before a member ---

# whether a name was met
def met(got: Walk.Try) -> Bool:  # noqa: L001 only proofs read it
  match got:
    case Walk.Try{_, hit}:
      hit

# a later member met had its comma
def try_comma(
  past: Walk.Past,
  +name: String,
  +left: Nat,
  +at: U32,
  hit: {met(Walk.try.sep(past, name, left, at)) == True{} : Bool}
) -> {passed_it(past) == True{} : Bool}:
  match past:
    case Walk.Past{Walk.Cur{_, _, _}, True{}}:
      {==}
    case Walk.Past{Walk.Cur{_, _, _}, False{}}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hit))

# whether a member was skipped
def went(got: Walk.Skipped) -> Bool:  # noqa: L001 only proofs read it
  match got:
    case Walk.Skipped{_, ok}:
      ok

# and so had a later member skipped
def skip_comma_passed(
  past: Walk.Past,
  +names: List<&2, String>,
  +left: Nat,
  +at: U32,
  ok: {went(Walk.skip.name(past, names, left, at)) == True{} : Bool}
) -> {passed_it(past) == True{} : Bool}:
  match past:
    case Walk.Past{Walk.Cur{_, _, _}, True{}}:
      {==}
    case Walk.Past{Walk.Cur{_, _, _}, False{}}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(ok))
