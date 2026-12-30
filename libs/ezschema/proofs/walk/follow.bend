# The walk follows the reader: what each of its modes takes, the reader reads
# to a value that the reading of a parsed value takes to the same result, and
# the words are as they were. One lemma a mode, by induction on the fuel.
import Base
import ezjson@1.13.0.0/src/lex.bend as Lex
import ezjson@1.13.0.0/src/octets.bend as Octets
import ezjson@1.13.0.0/src/parse.bend as Parse
import ezjson@1.13.0.0/src/read.bend as Read
import ezjson@1.13.0.0/src/utf8.bend as Utf8
import ezjson@1.13.0.0/src/value.bend as V
import ezjson@1.13.0.0/src/facts/octets/held.bend as Held
import ../../src/check.bend as Check
import ../../src/declared.bend as Declared
import ../../src/number.bend as N
import ../../src/quick.bend as Quick
import ../../src/shape.bend as S
import ../../src/walk.bend as Walk
import ../../src/facts/bools.bend as Bools
import ../../src/facts/text.bend as Text
import ../../laws/defs/Walked.bend as Walked
import ./reader.bend as R
import ./frame.bend as F
import ./words.bend as W
import ./numbers.bend as Nums
import ./texts.bend as T
import ./shapes.bend as Sh
import ./members.bend as M

# --- lists ---

# appending is one way either end first
def assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>)
  -> {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs))
    : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +more}:
      Equal.cong(List<&2, A>, List<&2, A>, l => x <> l, List.append(&2, A, List.append(&2, A, more, ys), zs),
        List.append(&2, A, more, List.append(&2, A, ys, zs)), assoc(A, more, ys, zs))

# turned back onto more, a list is turned back and then followed by it
def turned_app(-A: Data, xs: List<&2, A>, +tail: List<&2, A>)
  -> {List.reverse.go(&2, A, xs, tail) == List.append(&2, A, List.reverse.go(&2, A, xs, []), tail) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +more}:
      %Equal.sym(List<&2, A>, List.reverse.go(&2, A, more, x <> tail),
          List.append(&2, A, List.reverse.go(&2, A, more, []), x <> tail), turned_app(A, more, x <> tail)) :
        {_ == List.append(&2, A, List.reverse.go(&2, A, more, [x]), tail) : List<&2, A>}
      %Equal.sym(List<&2, A>, List.reverse.go(&2, A, more, [x]),
          List.append(&2, A, List.reverse.go(&2, A, more, []), [x]), turned_app(A, more, [x])) :
        {List.append(&2, A, List.reverse.go(&2, A, more, []), x <> tail) == List.append(&2, A, _, tail) : List<&2, A>}
      Equal.sym(List<&2, A>, List.append(&2, A, List.append(&2, A, List.reverse.go(&2, A, more, []), [x]), tail),
        List.append(&2, A, List.reverse.go(&2, A, more, []), x <> tail),
        assoc(A, List.reverse.go(&2, A, more, []), [x], tail))

# nothing after a list
def app_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +more}:
      Equal.cong(List<&2, A>, List<&2, A>, l => x <> l, List.append(&2, A, more, []), more, app_nil(A, more))

# one more value read is the first of those after
def read_one(-A: Data, +value: A, +acc: List<&2, A>, +more: List<&2, A>)
  -> {List.append(&2, A, List.reverse(&2, A, value <> acc), more)
    == List.append(&2, A, List.reverse(&2, A, acc), value <> more) : List<&2, A>}:
  %Equal.sym(List<&2, A>, List.reverse.go(&2, A, acc, [value]),
      List.append(&2, A, List.reverse.go(&2, A, acc, []), [value]), turned_app(A, acc, [value])) :
    {List.append(&2, A, _, more) == List.append(&2, A, List.reverse.go(&2, A, acc, []), value <> more) : List<&2, A>}
  assoc(A, List.reverse.go(&2, A, acc, []), [value], more)

# --- the reader at a place for a value ---

# a `[` there opens an array whose items come next
def opens_arr(pl: F.Place, +more: List<&2, Parse.Frame>)
  -> {R.passed(1, F.top.of(pl), more)
    == Read.idle(Read.Open{Parse.FArr{V.JNil{}, Parse.SValue{}}}, F.under(pl, more)) : Read.Read}:
  match pl:
    case F.Rooted{}:
      {==}
    case F.Item{_}:
      {==}
    case F.Member{_, _}:
      {==}

# a `{` there opens an object whose first name comes next
def opens_obj(pl: F.Place, +more: List<&2, Parse.Frame>)
  -> {R.passed(3, F.top.of(pl), more)
    == M.between_members(True{}, V.JNil{}, F.under(pl, more)) : Read.Read}:
  match pl:
    case F.Rooted{}:
      {==}
    case F.Item{_}:
      {==}
    case F.Member{_, _}:
      {==}

# a quote there opens a text
def opens_text(pl: F.Place, +more: List<&2, Parse.Frame>)
  -> {R.passed(7, F.top.of(pl), more) == T.opened(F.top.of(pl), more) : Read.Read}:
  match pl:
    case F.Rooted{}:
      {==}
    case F.Item{_}:
      {==}
    case F.Member{_, _}:
      {==}

# what closes under it is its value
def closed_here(pl: F.Place, +val: V.Json, +more: List<&2, Parse.Frame>)
  -> {Read.put.closed(val, F.under(pl, more)) == Read.put(val, F.top.of(pl), more) : Read.Read}:
  match pl:
    case F.Rooted{}:
      {==}
    case F.Item{_}:
      {==}
    case F.Member{_, _}:
      {==}

# a text there is its value
def text_here(pl: F.Place, +txt: String, +more: List<&2, Parse.Frame>)
  -> {Read.put.str(txt, F.top.of(pl), more) == Read.put(V.JStr{txt}, F.top.of(pl), more) : Read.Read}:
  match pl:
    case F.Rooted{}:
      {==}
    case F.Item{_}:
      {==}
    case F.Member{_, _}:
      {==}

# a `]` after an item closes the array
def closes_arr(before: V.Json, +more: List<&2, Parse.Frame>)
  -> {R.passed(2, Read.Open{Parse.FArr{before, Parse.SComma{}}}, more)
    == Read.put.closed(V.JArr{V.reverse(before, V.JNil{})}, more) : Read.Read}:
  match before:
    case V.JNull{}:
      {==}
    case V.JBool{_}:
      {==}
    case V.JNum{_}:
      {==}
    case V.JStr{_}:
      {==}
    case V.JArr{_}:
      {==}
    case V.JObj{_}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{_, _}:
      {==}
    case V.JPair{_, _, _}:
      {==}
    case V.JSpan{_, _}:
      {==}
    case V.JBind{_, _, _, _}:
      {==}

def closes_later(pairs: V.Json, +more: List<&2, Parse.Frame>)
  -> {Read.close.obj(Read.Open{Parse.FObj{pairs, "", Parse.SComma{}}}, more)
    == Read.put.closed(V.JObj{V.reverse(pairs, V.JNil{})}, more) : Read.Read}:
  match pairs:
    case V.JNull{}:
      {==}
    case V.JBool{_}:
      {==}
    case V.JNum{_}:
      {==}
    case V.JStr{_}:
      {==}
    case V.JArr{_}:
      {==}
    case V.JObj{_}:
      {==}
    case V.JNil{}:
      {==}
    case V.JCons{_, _}:
      {==}
    case V.JPair{_, _, _}:
      {==}
    case V.JSpan{_, _}:
      {==}
    case V.JBind{_, _, _, _}:
      {==}

# a `}` closes an object, after a member or before the first
def closes_obj(first: Bool, +pairs: V.Json, +more: List<&2, Parse.Frame>)
  -> {Read.between(R.class.of(4), Chr{0}, M.obj_top(first, pairs), more)
    == Read.put.closed(V.JObj{V.reverse(M.base(first, pairs), V.JNil{})}, more) : Read.Read}:
  match first:
    case True{}:
      {==}
    case False{}:
      closes_later(pairs, more)

# --- numbers as words ---

# a text found equal to another is it
def same_word(+txt: String, +other: String, found: {V.find.eq(txt, other) == True{} : Bool}) -> {txt == other : String}:
  Text.text_equal(txt, other, Equal.trans(Bool, String.eq(txt, other), V.find.eq(txt, other), True{},
    Equal.sym(Bool, V.find.eq(txt, other), String.eq(txt, other), Text.find_as_text(txt, other)), found))

# a number is not a word that is none
def never(+txt: String, +other: String, found: {V.find.eq(txt, other) == True{} : Bool},
  ok: {V.num.ok(txt) == True{} : Bool}, no: {V.num.ok(other) == False{} : Bool}) -> {False{} == True{} : Bool}:
  Equal.trans(Bool, False{}, V.num.ok(other), True{}, Equal.sym(Bool, V.num.ok(other), False{}, no),
    %same_word(txt, other, found) : {V.num.ok(_) == True{} : Bool}
    ok)

# by which of the three words it is
def number_is(+txt: String, n: Bool, t: Bool, f: Bool, +en: {V.find.eq(txt, "null") == n : Bool},
  +et: {V.find.eq(txt, "true") == t : Bool}, +ef: {V.find.eq(txt, "false") == f : Bool},
  +ok: {V.num.ok(txt) == True{} : Bool})
  -> {Read.word.at(n, t, f, V.num.ok(txt), txt) == Some{V.JNum{txt}} : Maybe<&2, V.Json>}:
  match n t f:
    case True{} _ _:
      Empty.absurd({Read.word.at(True{}, t, f, V.num.ok(txt), txt) == Some{V.JNum{txt}} : Maybe<&2, V.Json>},
        Bools.impossible(never(txt, "null", en, ok, {==})))
    case False{} True{} _:
      Empty.absurd({Read.word.at(False{}, True{}, f, V.num.ok(txt), txt) == Some{V.JNum{txt}} : Maybe<&2, V.Json>},
        Bools.impossible(never(txt, "true", et, ok, {==})))
    case False{} False{} True{}:
      Empty.absurd({Read.word.at(False{}, False{}, True{}, V.num.ok(txt), txt) == Some{V.JNum{txt}}
        : Maybe<&2, V.Json>}, Bools.impossible(never(txt, "false", ef, ok, {==})))
    case False{} False{} False{}:
      %Equal.sym(Bool, V.num.ok(txt), True{}, ok) :
        {Read.word.at(False{}, False{}, False{}, _, txt) == Some{V.JNum{txt}} : Maybe<&2, V.Json>}
      {==}

# a word that is a number says that number
def number_word(+txt: String, ok: {V.num.ok(txt) == True{} : Bool})
  -> {Read.word(txt) == Some{V.JNum{txt}} : Maybe<&2, V.Json>}:
  number_is(txt, V.find.eq(txt, "null"), V.find.eq(txt, "true"), V.find.eq(txt, "false"), {==}, {==}, {==}, ok)

# --- what a mode's result says ---

# `null` starts with a blank or an `n`
def Nulls(+tree: Held.Tree, +left0: Nat, +at0: U32, json: V.Json) -> Type:
  match json:
    case V.JNull{}:
      {Bool.or(Walk.blank(Read.kind(R.seen.at(tree, left0, at0))), U32.is_eq(R.seen.at(tree, left0, at0), 110))
        == True{} : Bool}
    case _:
      Unit

# a value from the octets left to the octets at a place: a JSON value there that
# the reading of a parsed value takes to it
def ValSpec(+tree: Held.Tree, +pl: F.Place, +more: List<&2, Parse.Frame>, +shape: S.Shape, +left0: Nat, +at0: U32,
  +value: S.Of(shape), +l: Nat, +a: U32) -> Type:
  &json: V.Json -> Sh.Reads(shape, json, value) & Nulls(tree, left0, at0, json) &
    (@stops: W.Stops(R.view(tree, l, a)) ->
      {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
        == R.over(Read.put(json, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>})

# the whole text's value: with no member too many
def TopSpec(+tree: Held.Tree, +shape: S.Shape, +left0: Nat, +at0: U32, +value: S.Of(shape), +l: Nat, +a: U32)
  -> Type:
  &json: V.Json -> Sh.Reads(shape, json, value) & {Walked.closed(shape, json) == True{} : Bool} &
    (@stops: W.Stops(R.view(tree, l, a)) ->
      {R.over(Read.idle(Read.Start{}, []), R.view(tree, left0, at0))
        == R.over(Read.put(json, Read.Start{}, []), R.view(tree, l, a)) : Maybe<&2, V.Json>})

# `null` is read only where it stood
def NullSays(json: V.Json, b: Bool) -> Type:
  match json:
    case V.JNull{}:
      {b == True{} : Bool}
    case _:
      Unit

# the same of a value that may be null, by whether `null` stood there
def NullSpec(+tree: Held.Tree, +pl: F.Place, +more: List<&2, Parse.Frame>, +of: S.Shape, +b: Bool, +left0: Nat,
  +at0: U32, +value: Maybe<&2, S.Of(of)>, +l: Nat, +a: U32) -> Type:
  &json: V.Json -> Sh.Reads(S.Opt{of}, json, value) & NullSays(json, b) &
    (@stops: W.Stops(R.view(tree, l, a)) ->
      {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
        == R.over(Read.put(json, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>})

# an array that is open with these cells, before or after an item
def arr_at(before: V.Json, slot: Parse.Slot, more: List<&2, Parse.Frame>) -> Read.Read:
  Read.idle(Read.Open{Parse.FArr{before, slot}}, more)

# the array closed after these items
def arr_done(before: V.Json, js: List<&2, V.Json>, more: List<&2, Parse.Frame>) -> Read.Read:
  Read.put.closed(V.JArr{V.reverse(Sh.stack(js, before), V.JNil{})}, more)

# items from where one has to stand, to past the `]`
def Items(+tree: Held.Tree, +js: List<&2, V.Json>, +left0: Nat, +at0: U32, +l: Nat, +a: U32) -> Type:
  @+more: List<&2, Parse.Frame> -> @+before: V.Json ->
    {R.over(arr_at(before, Parse.SValue{}, more), R.view(tree, left0, at0))
      == R.over(arr_done(before, js, more), R.view(tree, l, a)) : Maybe<&2, V.Json>}

# and from past an item
def Later(+tree: Held.Tree, +js: List<&2, V.Json>, +left0: Nat, +at0: U32, +l: Nat, +a: U32) -> Type:
  @+more: List<&2, Parse.Frame> -> @+before: V.Json ->
    {R.over(arr_at(before, Parse.SComma{}, more), R.view(tree, left0, at0))
      == R.over(arr_done(before, js, more), R.view(tree, l, a)) : Maybe<&2, V.Json>}

# the items left, the first at this place
def ItemsSpec(+tree: Held.Tree, +of: S.Shape, +left0: Nat, +at0: U32, +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>, +l: Nat, +a: U32) -> Type:
  &vs: List<&2, S.Of(of)> -> &js: List<&2, V.Json> ->
    {values == List.append(&2, S.Of(of), List.reverse(&2, S.Of(of), acc), vs) : List<&2, S.Of(of)>} &
    {Quick.read.turns(of, js, of) == Some{vs} : Maybe<&2, List<&2, S.Of(of)>>} &
    Items(tree, js, left0, at0, l, a)

# the items after one that ends at this place
def AfterSpec(+tree: Held.Tree, +of: S.Shape, +left0: Nat, +at0: U32, +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>, +l: Nat, +a: U32) -> Type:
  W.Stops(R.view(tree, left0, at0)) & (&vs: List<&2, S.Of(of)> -> &js: List<&2, V.Json> ->
    {values == List.append(&2, S.Of(of), List.reverse(&2, S.Of(of), acc), vs) : List<&2, S.Of(of)>} &
    {Quick.read.turns(of, js, of) == Some{vs} : Maybe<&2, List<&2, S.Of(of)>>} &
    Later(tree, js, left0, at0, l, a))

# a record's members from this place, to past the `}`
def FieldsSpec(+tree: Held.Tree, +shape: S.Shape, +record: S.Shape, +skips: Bool, +first: Bool, +left0: Nat,
  +at0: U32, +value: S.Of(shape), +l: Nat, +a: U32) -> Type:
  (@later: {first == False{} : Bool} -> W.Stops(R.view(tree, left0, at0))) &
  (&ms: List<&2, Sh.Mem> ->
    {Sh.keys(ms, Declared.names(shape), Declared.names(record), skips) == True{} : Bool} &
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), Declared.names(shape)) == True{} : Bool}) &
    (@+vs: List<&2, V.Json> -> {Quick.read.turns(shape, V.JObj{Sh.chain(ms)} <> vs, record)
      == Quick.cons(S.Of(shape), Some{value}, Quick.read.turns(shape, vs, record))
      : Maybe<&2, List<&2, S.Of(shape)>>}) &
    (@+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->
      {R.over(M.between_members(first, pairs, more), R.view(tree, left0, at0))
        == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(first, pairs)), V.JNil{})}, more),
          R.view(tree, l, a)) : Maybe<&2, V.Json>}))

# a field whose name was met: from where its value has to stand
def MetSpec(+tree: Held.Tree, +name: String, +presence: S.Presence, +of: S.Shape, +rest: S.Shape, +record: S.Shape,
  +skips: Bool, +left0: Nat, +at0: U32, value: Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
  +l: Nat, +a: U32) -> Type:
  match value:
    case Tuple{+h, +after}:
      &json: V.Json -> &ms: List<&2, Sh.Mem> ->
        {Sh.keys(ms, Declared.names(rest), Declared.names(record), skips) == True{} : Bool} &
        (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), Declared.names(rest)) == True{} : Bool}) &
        {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(presence, Some{json}), of)) == Some{h}
          : Maybe<&2, S.Held(presence, S.Of(of))>} &
        {Quick.read.turns(rest, [V.JObj{Sh.chain(ms)}], record) == Some{[after]} : Maybe<&2, List<&2, S.Of(rest)>>} &
        (@+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->
          {R.over(M.value_state(pairs, name, more), R.view(tree, left0, at0))
            == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, V.JPair{name, json, pairs}), V.JNil{})}, more),
              R.view(tree, l, a)) : Maybe<&2, V.Json>})

# --- what each mode says ---

def Got(-A: Data, got: Maybe<&2, A>, +l: Nat, +a: U32, spec: A -> Nat -> U32 -> Type) -> Type:
  match got:
    case Some{+value}:
      spec(value, l, a)
    case None{}:
      Unit

# the words are as they were, and what was taken, if anything, is so
def Done(-A: Data, +tree: Held.Tree, out: Walk.Out<A>, spec: A -> Nat -> U32 -> Type) -> Type:
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, got}:
      {words == Held.held(tree) : Array<U32>} & Got(A, got, l, a, spec)

# what was taken by a walk before this one
def got.of(-A: Data, out: Walk.Out<A>) -> Maybe<&2, A>:
  match out:
    case Walk.Out{_, got}:
      got

# the value of a field and those after it, after a value that was read before
def ThenSpec(+tree: Held.Tree, -A: Data, +B: S.Shape, +record: S.Shape, +skips: Bool, +first: Bool, +left0: Nat,
  +at0: U32, before: Maybe<&2, A>, value: Sigma<&2, &2, A, _ => S.Of(B)>, +l: Nat, +a: U32) -> Type:
  match value:
    case Tuple{+h, +after}:
      {before == Some{h} : Maybe<&2, A>} & FieldsSpec(tree, B, record, skips, first, left0, at0, after, l, a)

# a field, by whether its name was met
def TriedSpec(+tree: Held.Tree, hit: Bool, +name: String, +says: String, +presence: S.Presence, +of: S.Shape,
  +rest: S.Shape, +record: S.Shape, +skips: Bool, +first: Bool, +left0: Nat, +at0: U32,
  value: Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, +l: Nat, +a: U32) -> Type:
  match hit:
    case True{}:
      MetSpec(tree, name, presence, of, rest, record, skips, left0, at0, value, l, a)
    case False{}:
      FieldsSpec(tree, S.Row{name, says, presence, of, rest}, record, skips, first, left0, at0, value, l, a)

# whether a member was skipped makes the next one a later one
def next_first(skipped: Bool, first: Bool) -> Bool:
  match skipped:
    case True{}:
      False{}
    case False{}:
      first

# a record's end, by whether its `}` was passed
def ShutSpec(+tree: Held.Tree, ok: Bool, +record: S.Shape, +skips: Bool, +first: Bool, +left0: Nat, +at0: U32,
  +l: Nat, +a: U32) -> Type:
  match ok:
    case True{}:
      {l == left0 : Nat} & {a == at0 : U32}
    case False{}:
      FieldsSpec(tree, S.End{}, record, skips, first, left0, at0, Unit{}, l, a)

# an opened array, by whether it ended at once
def OpenSpec(+tree: Held.Tree, empty: Bool, +of: S.Shape, +left0: Nat, +at0: U32, +values: List<&2, S.Of(of)>,
  +l: Nat, +a: U32) -> Type:
  match empty:
    case True{}:
      {values == [] : List<&2, S.Of(of)>} & {l == left0 : Nat} & {a == at0 : U32}
    case False{}:
      ItemsSpec(tree, of, left0, at0, [], values, l, a)

# after a comma that was, or wasn't, there
def CommaSpec(+tree: Held.Tree, ok: Bool, +of: S.Shape, +left0: Nat, +at0: U32, +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>, +l: Nat, +a: U32) -> Type:
  match ok:
    case True{}:
      ItemsSpec(tree, of, left0, at0, acc, values, l, a)
    case False{}:
      AfterSpec(tree, of, left0, at0, acc, values, l, a)

# after the value a walk took before
def AfterClaim(+tree: Held.Tree, +of: S.Shape, before: Walk.Out<S.Of(of)>, +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>, +l: Nat, +a: U32) -> Type:
  match before:
    case Walk.Out{Walk.Cur{_, +left, +at}, got}:
      &value: S.Of(of) -> {got == Some{value} : Maybe<&2, S.Of(of)>} &
        AfterSpec(tree, of, left, at, value <> acc, values, l, a)

# after the value of a field
def ThenClaim(+tree: Held.Tree, +presence: S.Presence, +of: S.Shape, +rest: S.Shape, +record: S.Shape,
  +skips: Bool, +first: Bool, before: Walk.Out<S.Held(presence, S.Of(of))>,
  value: Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, +l: Nat, +a: U32) -> Type:
  match before:
    case Walk.Out{Walk.Cur{_, +left, +at}, got}:
      ThenSpec(tree, S.Held(presence, S.Of(of)), rest, record, skips, first, left, at, got, value, l, a)

# what each mode's walk says
def Claim(+tree: Held.Tree, m: Walk.Mode, out: Walk.Out<Walk.Reads(m)>) -> Type:
  match m:
    case Walk.Top{+shape, Walk.Cur{_, +left, +at}}:
      Done(S.Of(shape), tree, out, v => l => a => TopSpec(tree, shape, left, at, v, l, a))
    case Walk.Val{+shape, Walk.Cur{_, +left, +at}}:
      Done(S.Of(shape), tree, out, v => l => a =>
        @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, shape, left, at, v, l, a))
    case Walk.Open{+of, Walk.Arr{Walk.Cur{_, +left, +at}, +open, +empty}}:
      Done(List<&2, S.Of(of)>, tree, out, v => l => a =>
        {open == True{} : Bool} & OpenSpec(tree, empty, of, left, at, v, l, a))
    case Walk.After{+of, before, +acc}:
      Done(List<&2, S.Of(of)>, tree, out, v => l => a =>
        AfterClaim(tree, of, before, acc, v, l, a))
    case Walk.Comma{+of, Walk.Past{Walk.Cur{_, +left, +at}, +ok}, +acc}:
      Done(List<&2, S.Of(of)>, tree, out, v => l => a => CommaSpec(tree, ok, of, left, at, acc, v, l, a))
    case Walk.Null{+of, Walk.Perhaps{Walk.Cur{_, +left, +at}, +b}}:
      Done(Maybe<&2, S.Of(of)>, tree, out, v => l => a =>
        @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> NullSpec(tree, pl, more, of, b, left, at, v, l, a))
    case Walk.Record{+shape, Walk.Past{Walk.Cur{_, +left, +at}, +ok}, +skips}:
      Done(S.Of(shape), tree, out, v => l => a =>
        {ok == True{} : Bool} & FieldsSpec(tree, shape, shape, skips, True{}, left, at, v, l, a))
    case Walk.Fields{+shape, +record, +skips, +first, Walk.Cur{_, +left, +at}}:
      Done(S.Of(shape), tree, out, v => l => a => FieldsSpec(tree, shape, record, skips, first, left, at, v, l, a))
    case Walk.Field{+name, +says, +presence, +of, +rest, +record, +skips, +first,
        Walk.Try{Walk.Cur{_, +left, +at}, +hit}}:
      Done(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, tree, out, v => l => a =>
        TriedSpec(tree, hit, name, says, presence, of, rest, record, skips, first, left, at, v, l, a))
    case Walk.Miss{+name, +says, +presence, +of, +rest, +record, +skips, +first,
        Walk.Skipped{Walk.Cur{_, +left, +at}, +ok}}:
      Done(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, tree, out, v => l => a =>
        FieldsSpec(tree, S.Row{name, says, presence, of, rest}, record, skips, next_first(ok, first), left, at, v,
          l, a))
    case Walk.Then{+presence, +of, +rest, +record, +skips, +first, before}:
      Done(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, tree, out, v => l => a =>
        ThenClaim(tree, presence, of, rest, record, skips, first, before, v, l, a))
    case Walk.Shut{+record, +skips, +first, Walk.Past{Walk.Cur{_, +left, +at}, +ok}}:
      Done(Unit, tree, out, v => l => a => ShutSpec(tree, ok, record, skips, first, left, at, l, a))
    case Walk.Shutting{+record, +skips, Walk.Skipped{Walk.Cur{_, +left, +at}, +ok}}:
      Done(Unit, tree, out, v => l => a =>
        {ok == True{} : Bool} & FieldsSpec(tree, S.End{}, record, skips, False{}, left, at, Unit{}, l, a))
