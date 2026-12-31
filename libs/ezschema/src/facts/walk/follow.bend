# The walk follows the reader: what each of its modes takes, the reader reads
# to a value that the reading of a parsed value takes to the same result, and
# the words are as they were. One lemma a mode, by induction on the fuel.
import Base
import ezjson@1.15.0.0/src/lex.bend as Lex
import ezjson@1.15.0.0/src/octets.bend as Octets
import ezjson@1.15.0.0/src/parse.bend as Parse
import ezjson@1.15.0.0/src/read.bend as Read
import ezjson@1.15.0.0/src/utf8.bend as Utf8
import ezjson@1.15.0.0/src/value.bend as V
import ezjson@1.15.0.0/src/facts/octets/held.bend as Held
import ezjson@1.15.0.0/src/facts/octets.bend as Facts
import ../../check.bend as Check
import ../../declared.bend as Declared
import ../../number.bend as N
import ../../quick.bend as Quick
import ../../shape.bend as S
import ../../walk.bend as Walk
import ../../facts/bools.bend as Bools
import ../../facts/text.bend as Text
import ../defs/walked.bend as Walked
import ./reader.bend as R
import ./frame.bend as F
import ./words.bend as W
import ./numbers.bend as Nums
import ./texts.bend as T
import ./shapes.bend as Sh
import ./strict.bend as Strict
import ./members.bend as M
import ./slots.bend as P
import ../../form.bend as Form

# what an optional field's value comes to, read as one that may be null: a null
# in one that may be null is its none, not a missing field
def cleared(of: S.Shape, value: Maybe<&2, S.Of(of)>) -> Maybe<&2, S.Of(of)>:  # noqa: L001 only proofs read it
  match value:
    case Some{value}:
      Some{value}
    case None{}:
      S.unsent(of)

# the same of what was read
def cleared.out(of: S.Shape, out: Walk.Out<Maybe<&2, S.Of(of)>>) -> Walk.Out<Maybe<&2, S.Of(of)>>:
  match out:
    case Walk.Out{st, Some{value}}:
      Walk.Out{st, Some{cleared(of, value)}}
    case Walk.Out{st, None{}}:
      Walk.Out{st, None{}}

# --- lists ---

# appending is one way either end first
def assoc(
  -A: Data,
  xs: List<&2, A>,
  +ys: List<&2, A>,
  +zs: List<&2, A>
) -> {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs,
  List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +more}:
      Equal.cong(List<&2, A>, List<&2, A>, l => x <> l, List.append(&2, A, List.append(&2, A, more, ys), zs),
        List.append(&2, A, more, List.append(&2, A, ys, zs)), assoc(A, more, ys, zs))

# turned back onto more, a list is turned back and then followed by it
def turned_app(
  -A: Data,
  xs: List<&2, A>,
  +tail: List<&2, A>
) -> {List.reverse.go(&2, A, xs, tail) == List.append(&2, A, List.reverse.go(&2, A, xs, []), tail) : List<&2, A>}:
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
def read_one(
  -A: Data,
  +value: A,
  +acc: List<&2, A>,
  +more: List<&2, A>
) -> {List.append(&2, A, List.reverse(&2, A, value <> acc), more)
  == List.append(&2, A, List.reverse(&2, A, acc), value <> more) : List<&2, A>}:
  %Equal.sym(List<&2, A>, List.reverse.go(&2, A, acc, [value]),
      List.append(&2, A, List.reverse.go(&2, A, acc, []), [value]), turned_app(A, acc, [value])) :
    {List.append(&2, A, _, more) == List.append(&2, A, List.reverse.go(&2, A, acc, []), value <> more) : List<&2, A>}
  assoc(A, List.reverse.go(&2, A, acc, []), [value], more)

# --- the reader at a place for a value ---

# a `[` there opens an array whose items come next
def opens_arr(
  pl: F.Place,
  +more: List<&2, Parse.Frame>
) -> {R.passed(1, F.top.of(pl), more) == Read.idle(Read.Open{Parse.FArr{V.JNil{}, Parse.SValue{}}},
  F.under(pl, more)) : Read.Read}:
  match pl:
    case F.Rooted{}:
      {==}
    case F.Item{_}:
      {==}
    case F.Member{_, _}:
      {==}

# a `{` there opens an object whose first name comes next
def opens_obj(
  pl: F.Place,
  +more: List<&2, Parse.Frame>
) -> {R.passed(3, F.top.of(pl), more) == M.between_members(True{}, V.JNil{}, F.under(pl, more)) : Read.Read}:
  match pl:
    case F.Rooted{}:
      {==}
    case F.Item{_}:
      {==}
    case F.Member{_, _}:
      {==}

# a quote there opens a text
def opens_text(
  pl: F.Place,
  +more: List<&2, Parse.Frame>
) -> {R.passed(7, F.top.of(pl), more) == T.opened(F.top.of(pl), more) : Read.Read}:
  match pl:
    case F.Rooted{}:
      {==}
    case F.Item{_}:
      {==}
    case F.Member{_, _}:
      {==}

# what closes under it is its value
def closed_here(
  pl: F.Place,
  +val: V.Json,
  +more: List<&2, Parse.Frame>
) -> {Read.put.closed(val, F.under(pl, more)) == Read.put(val, F.top.of(pl), more) : Read.Read}:
  match pl:
    case F.Rooted{}:
      {==}
    case F.Item{_}:
      {==}
    case F.Member{_, _}:
      {==}

# a text there is its value
def text_here(
  pl: F.Place,
  +txt: String,
  +more: List<&2, Parse.Frame>
) -> {Read.put.str(txt, F.top.of(pl), more) == Read.put(V.JStr{txt}, F.top.of(pl), more) : Read.Read}:
  match pl:
    case F.Rooted{}:
      {==}
    case F.Item{_}:
      {==}
    case F.Member{_, _}:
      {==}

# a `]` after an item closes the array
def closes_arr(
  before: V.Json,
  +more: List<&2, Parse.Frame>
) -> {R.passed(2, Read.Open{Parse.FArr{before, Parse.SComma{}}}, more)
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

# a `}` after a comma's pairs closes the object those pairs make
def closes_later(
  pairs: V.Json,
  +more: List<&2, Parse.Frame>
) -> {Read.close.obj(Read.Open{Parse.FObj{pairs, "", Parse.SComma{}}}, more)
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
def closes_obj(
  first: Bool,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>
) -> {Read.between(R.class.of(4), Chr{0}, M.obj_top(first, pairs), more)
  == Read.put.closed(V.JObj{V.reverse(M.base(first, pairs), V.JNil{})}, more) : Read.Read}:
  match first:
    case True{}:
      {==}
    case False{}:
      closes_later(pairs, more)

# --- numbers as words ---

# a text found equal to another is it
def same_word(+txt: String, +other: String, found: {V.find.eq(txt, other) == True{} : Bool}) ->  # noqa: S003
  {txt == other : String}:
  Text.text_equal(txt, other, Equal.trans(Bool, String.eq(txt, other), V.find.eq(txt, other), True{},
    Equal.sym(Bool, V.find.eq(txt, other), String.eq(txt, other), Text.find_as_text(txt, other)), found))

# a number is not a word that is none
def never(
  +txt: String,
  +other: String,
  found: {V.find.eq(txt, other) == True{} : Bool},
  ok: {V.num.ok(txt) == True{} : Bool},
  no: {V.num.ok(other) == False{} : Bool}
) -> {False{} == True{} : Bool}:
  Equal.trans(Bool, False{}, V.num.ok(other), True{}, Equal.sym(Bool, V.num.ok(other), False{}, no),
    %same_word(txt, other, found) : {V.num.ok(_) == True{} : Bool}
    ok)

# by which of the three words it is
def number_is(
  +txt: String,
  n: Bool,
  t: Bool,
  f: Bool,
  +en: {V.find.eq(txt, "null") == n : Bool},
  +et: {V.find.eq(txt, "true") == t : Bool},
  +ef: {V.find.eq(txt, "false") == f : Bool},
  +ok: {V.num.ok(txt) == True{} : Bool}
) -> {Read.word.at(n, t, f, V.num.ok(txt), txt) == Some{V.JNum{txt}} : Maybe<&2, V.Json>}:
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
def number_word(
  +txt: String,
  ok: {V.num.ok(txt) == True{} : Bool}
) -> {Read.word(txt) == Some{V.JNum{txt}} : Maybe<&2, V.Json>}:
  number_is(txt, V.find.eq(txt, "null"), V.find.eq(txt, "true"), V.find.eq(txt, "false"), {==}, {==}, {==}, ok)

# --- what a mode's result says ---

# `null` starts with a blank or an `n`
def Nulls(+tree: Held.Tree, +left0: Nat, +at0: U32, json: V.Json) -> Type:  # noqa: L001 only proofs read it
  match json:
    case V.JNull{}:
      {Bool.or(Walk.blank(Read.kind(R.seen.at(tree, left0, at0))), U32.is_eq(R.seen.at(tree, left0, at0), 110))
        == True{} : Bool}
    case _:
      Unit

# a value from the octets left to the octets at a place: a JSON value there that
# the reading of a parsed value takes to it
def ValSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +shape: S.Shape,
  +left0: Nat,
  +at0: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32
) -> Type:
  &json: V.Json -> Sh.Reads(shape, json, value) & Nulls(tree, left0, at0, json) &
    (@stops: W.Stops(R.view(tree, l, a)) ->
      {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
        == R.over(Read.put(json, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>})

# the whole text's value: with no member too many
def TopSpec(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +left0: Nat,
  +at0: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32
) -> Type:
  &json: V.Json -> Sh.Reads(shape, json, value) & {Walked.closed(shape, json) == True{} : Bool} &
    (@stops: W.Stops(R.view(tree, l, a)) ->
      {R.over(Read.idle(Read.Start{}, []), R.view(tree, left0, at0))
        == R.over(Read.put(json, Read.Start{}, []), R.view(tree, l, a)) : Maybe<&2, V.Json>})

# `null` is read only where it stood
def NullSays(json: V.Json, b: Bool) -> Type:  # noqa: L001 only proofs read it
  match json:
    case V.JNull{}:
      {b == True{} : Bool}
    case _:
      Unit

# the same of a value that may be null, by whether `null` stood there
def NullSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +of: S.Shape,
  +b: Bool,
  +left0: Nat,
  +at0: U32,
  +value: Maybe<&2, S.Of(of)>,
  +l: Nat,
  +a: U32
) -> Type:
  &json: V.Json -> Sh.Reads(S.Opt{of}, json, value) & NullSays(json, b) &
    (@stops: W.Stops(R.view(tree, l, a)) ->
      {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
        == R.over(Read.put(json, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>})

# an array that is open with these cells, before or after an item
def arr_at(before: V.Json, slot: Parse.Slot, more: List<&2, Parse.Frame>) -> Read.Read:  # noqa: L001
  Read.idle(Read.Open{Parse.FArr{before, slot}}, more)

# the array closed after these items
def arr_done(before: V.Json, js: List<&2, V.Json>, more: List<&2, Parse.Frame>) -> Read.Read:  # noqa: L001
  Read.put.closed(V.JArr{V.reverse(Sh.stack(js, before), V.JNil{})}, more)

# --- what each mode says ---

# what is claimed of a taken value, and nothing when there is none
def Got(-A: Data, got: Maybe<&2, A>, +l: Nat, +a: U32, spec: A -> Nat -> U32 -> Type) -> Type:  # noqa: L001
  match got:
    case Some{+value}:
      spec(value, l, a)
    case None{}:
      Unit

# the words are as they were, and what was taken, if anything, is so
def Done(-A: Data, +tree: Held.Tree, out: Walk.Out<A>, spec: A -> Nat -> U32 -> Type) -> Type:  # noqa: L001
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, got}:
      {words == Held.held(tree) : Array<U32>} & Got(A, got, l, a, spec)

# what was taken by a walk before this one
def got.of(-A: Data, out: Walk.Out<A>) -> Maybe<&2, A>:
  match out:
    case Walk.Out{_, got}:
      got

# the members left of a record, after some pairs
def Membered(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left0: Nat,
  +at0: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json
) -> Type:
  &ms: List<&2, Sh.Mem> ->
    {Sh.keys(ms, Declared.names(shape), Declared.names(record), skips) == True{} : Bool} &
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), Declared.names(shape)) == True{} : Bool}) &
    (@+vs: List<&2, V.Json> -> {Quick.read.turns(shape, V.JObj{Sh.chain(ms)} <> vs, record)
      == Quick.cons(S.Of(shape), Some{value}, Quick.read.turns(shape, vs, record))
      : Maybe<&2, List<&2, S.Of(shape)>>}) &
    {R.over(M.between_members(first, pairs, more), R.view(tree, left0, at0))
      == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(first, pairs)), V.JNil{})}, more),
        R.view(tree, l, a)) : Maybe<&2, V.Json>}

# a record's members from this place, to past the `}`
def FieldsSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left0: Nat,
  +at0: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32
) -> Type:
  (@later: {first == False{} : Bool} -> W.Stops(R.view(tree, left0, at0))) &
  (@+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->
    Membered(tree, shape, record, skips, first, left0, at0, value, l, a, more, pairs))

# the value of a field and those after it, after a value that was read before
def ThenSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  -A: Data,
  +B: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left0: Nat,
  +at0: U32,
  before: Maybe<&2, A>,
  value: Sigma<&2, &2, A, _ => S.Of(B)>,
  +l: Nat,
  +a: U32
) -> Type:
  match value:
    case Tuple{+h, +after}:
      {before == Some{h} : Maybe<&2, A>} & FieldsSpec(tree, B, record, skips, first, left0, at0, after, l, a)

# a named field from where its value has to stand, after some pairs
def Valued(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +left0: Nat,
  +at0: U32,
  +h: S.Held(presence, S.Of(of)),
  +after: S.Of(rest),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json
) -> Type:
  &json: V.Json -> &ms: List<&2, Sh.Mem> ->
    {Sh.keys(ms, Declared.names(rest), Declared.names(record), skips) == True{} : Bool} &
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), Declared.names(rest)) == True{} : Bool}) &
    {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), Some{json}), of)) == Some{h}
      : Maybe<&2, S.Held(presence, S.Of(of))>} &
    {Quick.read.turns(rest, [V.JObj{Sh.chain(ms)}], record) == Some{[after]} : Maybe<&2, List<&2, S.Of(rest)>>} &
    {R.over(M.value_state(pairs, name, more), R.view(tree, left0, at0))
      == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, V.JPair{name, json, pairs}), V.JNil{})}, more),
        R.view(tree, l, a)) : Maybe<&2, V.Json>}

# a field whose name was met: from where its value has to stand
def MetSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +left0: Nat,
  +at0: U32,
  value: Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
  +l: Nat,
  +a: U32
) -> Type:
  match value:
    case Tuple{+h, +after}:
      @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->
        Valued(tree, name, presence, of, rest, record, skips, left0, at0, h, after, l, a, more, pairs)

# a field, by whether its name was met
def TriedSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  hit: Bool,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left0: Nat,
  +at0: U32,
  value: Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
  +l: Nat,
  +a: U32
) -> Type:
  match hit:
    case True{}:
      MetSpec(tree, name, presence, of, rest, record, skips, left0, at0, value, l, a)
    case False{}:
      FieldsSpec(tree, S.Row{name, says, presence, of, rest}, record, skips, first, left0, at0, value, l, a)

# whether a member was skipped makes the next one a later one
def next_first(skipped: Bool, first: Bool) -> Bool:  # noqa: L001 only proofs read it
  match skipped:
    case True{}:
      False{}
    case False{}:
      first

# a record's end, by whether its `}` was passed
def ShutSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  ok: Bool,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left0: Nat,
  +at0: U32,
  +value: Unit,
  +l: Nat,
  +a: U32
) -> Type:
  match ok:
    case True{}:
      {l == left0 : Nat} & {a == at0 : U32}
    case False{}:
      FieldsSpec(tree, S.End{}, record, skips, first, left0, at0, value, l, a)

# the items left, after what is open: their values, and the reader over them
def Onward(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +vs: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +before: V.Json,
  +slot: Parse.Slot
) -> Type:
  &js: List<&2, V.Json> -> {Quick.read.turns(of, js, of) == Some{vs} : Maybe<&2, List<&2, S.Of(of)>>} &
    {R.over(arr_at(before, slot, more), R.view(tree, left0, at0))
      == R.over(arr_done(before, js, more), R.view(tree, l, a)) : Maybe<&2, V.Json>}

# the items left, the first at this place
def ItemsSpec(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32
) -> Type:
  &vs: List<&2, S.Of(of)> ->
    {values == List.append(&2, S.Of(of), List.reverse(&2, S.Of(of), acc), vs) : List<&2, S.Of(of)>} &
    (@+more: List<&2, Parse.Frame> -> @+before: V.Json ->
      Onward(tree, of, left0, at0, vs, l, a, more, before, Parse.SValue{}))

# an opened array, by whether it ended at once
def OpenSpec(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  empty: Bool,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32
) -> Type:
  match empty:
    case True{}:
      {values == [] : List<&2, S.Of(of)>} & {l == left0 : Nat} & {a == at0 : U32}
    case False{}:
      ItemsSpec(tree, of, left0, at0, [], values, l, a)

# the items after one that ends at this place
def AfterSpec(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32
) -> Type:
  W.Stops(R.view(tree, left0, at0)) & (&vs: List<&2, S.Of(of)> ->
    {values == List.append(&2, S.Of(of), List.reverse(&2, S.Of(of), acc), vs) : List<&2, S.Of(of)>} &
    (@+more: List<&2, Parse.Frame> -> @+before: V.Json ->
      Onward(tree, of, left0, at0, vs, l, a, more, before, Parse.SComma{})))

# after a comma that was, or wasn't, there
def CommaSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  ok: Bool,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32
) -> Type:
  match ok:
    case True{}:
      ItemsSpec(tree, of, left0, at0, acc, values, l, a)
    case False{}:
      AfterSpec(tree, of, left0, at0, acc, values, l, a)

# what a field's value is to the record that reads it, after some pairs
def Slot(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +presence: S.Presence,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +x: S.Held(presence, S.Of(of)),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json
) -> Type:
  &json: V.Json ->
    {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), Some{json}), of)) == Some{x}
      : Maybe<&2, S.Held(presence, S.Of(of))>} &
    (@stops: W.Stops(R.view(tree, l, a)) ->
      {R.over(M.value_state(pairs, name, more), R.view(tree, left0, at0))
        == R.over(M.between_members(False{}, V.JPair{name, json, pairs}, more), R.view(tree, l, a))
        : Maybe<&2, V.Json>})

# --- the members in any order ---

# the members left of a record, from this place to past the `}`, with what was
# read of its fields before
def PickSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left0: Nat,
  +at0: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32
) -> Type:
  (@later: {first == False{} : Bool} -> W.Stops(R.view(tree, left0, at0))) &
  (@+more: List<&2, Parse.Frame> -> @+pairs: V.Json -> &ms: List<&2, Sh.Mem> ->
    {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips) == True{} : Bool} &
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), P.unfilled(shape, slots)) == True{} : Bool}) &
    P.Picked(shape, value, slots, ms, shape) &
    {R.over(M.between_members(first, pairs, more), R.view(tree, left0, at0))
      == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(first, pairs)), V.JNil{})}, more),
        R.view(tree, l, a)) : Maybe<&2, V.Json>})

# the members left, by whether the `}` was passed
def PickPast(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  ok: Bool,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left0: Nat,
  +at0: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32
) -> Type:
  match ok:
    case True{}:
      {l == left0 : Nat} & {a == at0 : U32} & P.Picked(shape, value, slots, [], shape)
    case False{}:
      PickSpec(tree, shape, skips, first, slots, left0, at0, value, l, a)

# after a member was given to the fields, or wasn't
def PickedSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  got: Maybe<&2, Walk.Slots(shape)>,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left0: Nat,
  +at0: U32,
  +left1: Nat,
  +at1: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32
) -> Type:
  match got:
    case Some{+filled}:
      PickSpec(tree, shape, skips, False{}, filled, left1, at1, value, l, a)
    case None{}:
      PickSpec(tree, shape, skips, first, slots, left0, at0, value, l, a)

# a member, from after its quote, given to one of these fields
def PutSpec(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +slots: Walk.Slots(shape),
  +left0: Nat,
  +at0: U32,
  +filled: Walk.Slots(shape),
  +l: Nat,
  +a: U32
) -> Type:
  @+more: List<&2, Parse.Frame> -> @+pairs: V.Json -> &key: String -> &json: V.Json ->
    (@stops: W.Stops(R.view(tree, l, a)) ->
      {R.over(T.opened(M.key_top(pairs), more), R.view(tree, left0, at0))
        == R.over(M.between_members(False{}, V.JPair{key, json, pairs}, more), R.view(tree, l, a))
        : Maybe<&2, V.Json>}) &
    {Declared.has(key, Declared.names(shape)) == True{} : Bool} &
    {Walked.without(key, P.unfilled(shape, slots)) == P.unfilled(shape, filled) : List<&2, String>} &
    {Declared.has(key, P.unfilled(shape, slots)) == True{} : Bool} &
    (@+record: S.Shape -> @+ms: List<&2, Sh.Mem> -> @+value: S.Of(shape) ->
      @got: P.Picked(shape, value, filled, ms, record) ->
        P.Picked(shape, value, slots, Sh.Mem{key, json} <> ms, record))

# a member at a field, by whether it has the field's name
def HitSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  hit: Bool,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  +left0: Nat,
  +at0: U32,
  +slot: Maybe<&2, S.Held(presence, S.Of(of))>,
  +filled: Walk.Slots(rest),
  +l: Nat,
  +a: U32
) -> Type:
  match hit:
    case True{}:
      &x: S.Held(presence, S.Of(of)) -> {slot == Some{x} : Maybe<&2, S.Held(presence, S.Of(of))>} &
        {filled == others : Walk.Slots(rest)} &
        (@+name: String -> @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->
          Slot(tree, name, presence, of, left0, at0, x, l, a, more, pairs))
    case False{}:
      {slot == None{} : Maybe<&2, S.Held(presence, S.Of(of))>} &
        PutSpec(tree, rest, others, left0, at0, filled, l, a)

# HitSpec of a slot and those after it
def HitAt(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  hit: Bool,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  +left0: Nat,
  +at0: U32,
  value: Sigma<&2, &2, Maybe<&2, S.Held(presence, S.Of(of))>, _ => Walk.Slots(rest)>,
  +l: Nat,
  +a: U32
) -> Type:
  match value:
    case Tuple{+slot, +filled}:
      HitSpec(tree, hit, presence, of, rest, others, left0, at0, slot, filled, l, a)

# what a walk says once it has taken a value: the value it was given, where it was
def AgainSpec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  got: Maybe<&2, S.Of(shape)>,
  +skips: Bool,
  +left0: Nat,
  +at0: U32,
  +left1: Nat,
  +at1: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32
) -> Type:
  match got:
    case Some{+x}:
      {value == x : S.Of(shape)} & {l == left1 : Nat} & {a == at1 : U32}
    case None{}:
      FieldsSpec(tree, shape, shape, skips, True{}, left0, at0, value, l, a)

# after the value a walk took before
def AfterClaim(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  before: Walk.Out<S.Of(of)>,
  +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32
) -> Type:
  match before:
    case Walk.Out{Walk.Cur{_, +left, +at}, got}:
      &value: S.Of(of) -> {got == Some{value} : Maybe<&2, S.Of(of)>} &
        AfterSpec(tree, of, left, at, value <> acc, values, l, a)

# after the value of a field
def ThenClaim(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  before: Walk.Out<S.Held(presence, S.Of(of))>,
  value: Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
  +l: Nat,
  +a: U32
) -> Type:
  match before:
    case Walk.Out{Walk.Cur{_, +left, +at}, got}:
      ThenSpec(tree, S.Held(presence, S.Of(of)), rest, record, skips, first, left, at, got, value, l, a)

# what each mode's walk says
def Claim(+tree: Held.Tree, m: Walk.Mode, out: Walk.Out<Walk.Reads(m)>) -> Type:  # noqa: L001 only proofs read it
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
    # nothing is claimed of it: a proof reads it as `Null` and then clears
    case Walk.Opted{_, _}:
      Unit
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
      Done(Unit, tree, out, v => l => a => ShutSpec(tree, ok, record, skips, first, left, at, v, l, a))
    case Walk.Shutting{+record, +skips, Walk.Skipped{Walk.Cur{_, +left, +at}, +ok}}:
      Done(Unit, tree, out, v => l => a =>
        {ok == True{} : Bool} & FieldsSpec(tree, S.End{}, record, skips, False{}, left, at, v, l, a))
    case Walk.Again{+shape, +skips, +left, +at, Walk.Out{Walk.Cur{_, +l1, +a1}, got}}:
      Done(S.Of(shape), tree, out, v => l => a => AgainSpec(tree, shape, got, skips, left, at, l1, a1, v, l, a))
    case Walk.Anew{+shape, +skips, Walk.Past{Walk.Cur{_, +left, +at}, +ok}}:
      Done(S.Of(shape), tree, out, v => l => a =>
        {ok == True{} : Bool} & FieldsSpec(tree, shape, shape, skips, True{}, left, at, v, l, a))
    case Walk.Pick{+shape, +skips, +first, +slots, Walk.Past{Walk.Cur{_, +left, +at}, +ok}}:
      Done(S.Of(shape), tree, out, v => l => a => PickPast(tree, ok, shape, skips, first, slots, left, at, v, l, a))
    case Walk.Picked{+shape, +skips, +first, +slots, +left, +at, Walk.Out{Walk.Cur{_, +l1, +a1}, got}}:
      Done(S.Of(shape), tree, out, v => l => a =>
        PickedSpec(tree, shape, got, skips, first, slots, left, at, l1, a1, v, l, a))
    case Walk.Passed{+shape, +skips, +slots, Walk.Skipped{Walk.Cur{_, +left, +at}, +ok}}:
      Done(S.Of(shape), tree, out, v => l => a =>
        {ok == True{} : Bool} & PickSpec(tree, shape, skips, False{}, slots, left, at, v, l, a))
    case Walk.Put{+shape, +slots, Walk.Past{Walk.Cur{_, +left, +at}, +ok}}:
      Done(Walk.Slots(shape), tree, out, v => l => a =>
        {ok == True{} : Bool} & PutSpec(tree, shape, slots, left, at, v, l, a))
    case Walk.Hit{+presence, +of, +rest, +others, Walk.Try{Walk.Cur{_, +left, +at}, +hit}}:
      Done(Sigma<&2, &2, Maybe<&2, S.Held(presence, S.Of(of))>, _ => Walk.Slots(rest)>, tree, out, v => l => a =>
        HitAt(tree, hit, presence, of, rest, others, left, at, v, l, a))

# --- what each mode needs ---

# the words are the tree's
def Words(+tree: Held.Tree, words: Array<U32>) -> Type:  # noqa: L001 only proofs read it
  {words == Held.held(tree) : Array<U32>}

# the names a record's fields may be met with are the whole record's
def Within(shape: S.Shape, +record: S.Shape) -> Type:  # noqa: L001 only proofs read it
  {Sh.within(Declared.names(shape), Declared.names(record)) == True{} : Bool}

# the shape is one the walk may be given
def Proper(shape: S.Shape) -> Type:  # noqa: L001 only proofs read it
  {Declared.proper(shape) == True{} : Bool}

# the shape is a record's
def Record(shape: S.Shape) -> Type:  # noqa: L001 only proofs read it
  {Declared.is_record(shape) == True{} : Bool}

# what has to hold where a mode starts, for its claim to follow
def Pre(+tree: Held.Tree, m: Walk.Mode) -> Type:  # noqa: L001 only proofs read it
  match m:
    case Walk.Top{+shape, Walk.Cur{words, _, _}}:
      Words(tree, words) & Proper(shape)
    case Walk.Val{+shape, Walk.Cur{words, _, _}}:
      Words(tree, words) & Proper(shape)
    case Walk.Open{+of, Walk.Arr{Walk.Cur{words, _, _}, _, _}}:
      Words(tree, words) & Proper(of)
    case Walk.After{+of, Walk.Out{Walk.Cur{words, _, _}, _}, _}:
      Words(tree, words) & Proper(of)
    case Walk.Comma{+of, Walk.Past{Walk.Cur{words, _, _}, _}, _}:
      Words(tree, words) & Proper(of)
    case Walk.Null{+of, Walk.Perhaps{Walk.Cur{words, +left, +at}, +b}}:
      Words(tree, words) & Proper(of) & {Walk.blank(Read.kind(R.seen.at(tree, left, at))) == False{} : Bool} &
        {U32.is_eq(R.seen.at(tree, left, at), 110) == b : Bool}
    case Walk.Opted{_, _}:
      Empty
    case Walk.Record{+shape, Walk.Past{Walk.Cur{words, _, _}, _}, _}:
      Words(tree, words) & Proper(shape) & Record(shape)
    case Walk.Fields{+shape, +record, _, _, Walk.Cur{words, _, _}}:
      Words(tree, words) & Proper(shape) & Record(shape) & Within(shape, record)
    case Walk.Field{+name, +says, +presence, +of, +rest, +record, _, _, Walk.Try{Walk.Cur{words, _, _}, _}}:
      Words(tree, words) & Proper(S.Row{name, says, presence, of, rest}) &
        Within(S.Row{name, says, presence, of, rest}, record)
    case Walk.Miss{+name, +says, +presence, +of, +rest, +record, _, _, Walk.Skipped{Walk.Cur{words, _, _}, _}}:
      Words(tree, words) & Proper(S.Row{name, says, presence, of, rest}) &
        Within(S.Row{name, says, presence, of, rest}, record)
    case Walk.Then{_, _, +rest, +record, _, _, Walk.Out{Walk.Cur{words, _, _}, _}}:
      Words(tree, words) & Proper(rest) & Record(rest) & Within(rest, record)
    case Walk.Shut{_, _, _, Walk.Past{Walk.Cur{words, _, _}, _}}:
      Words(tree, words)
    case Walk.Shutting{_, _, Walk.Skipped{Walk.Cur{words, _, _}, _}}:
      Words(tree, words)
    case Walk.Again{+shape, _, _, _, Walk.Out{Walk.Cur{words, _, _}, _}}:
      Words(tree, words) & Proper(shape) & Record(shape)
    case Walk.Anew{+shape, _, Walk.Past{Walk.Cur{words, _, _}, _}}:
      Words(tree, words) & Proper(shape) & Record(shape)
    case Walk.Pick{+shape, _, _, _, Walk.Past{Walk.Cur{words, _, _}, _}}:
      Words(tree, words) & Proper(shape) & Record(shape)
    case Walk.Picked{+shape, _, _, _, _, _, Walk.Out{Walk.Cur{words, _, _}, _}}:
      Words(tree, words) & Proper(shape) & Record(shape)
    case Walk.Passed{+shape, _, _, Walk.Skipped{Walk.Cur{words, _, _}, _}}:
      Words(tree, words) & Proper(shape) & Record(shape)
    case Walk.Put{+shape, _, Walk.Past{Walk.Cur{words, _, _}, _}}:
      Words(tree, words) & Proper(shape)
    case Walk.Hit{_, +of, +rest, _, Walk.Try{Walk.Cur{words, _, _}, _}}:
      Words(tree, words) & Proper(of) & Proper(rest)

# nothing is claimed of a walk that took nothing
def lost_claim(m: Walk.Mode, +tree: Held.Tree, pre: Pre(tree, m)) -> Claim(tree, m, Walk.lost(m)):  # noqa: L001,S010
  match m:
    case Walk.Top{_, Walk.Cur{_, _, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Val{_, Walk.Cur{_, _, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Open{_, Walk.Arr{Walk.Cur{_, _, _}, _, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.After{_, Walk.Out{Walk.Cur{_, _, _}, _}, _}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Comma{_, Walk.Past{Walk.Cur{_, _, _}, _}, _}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Null{_, Walk.Perhaps{Walk.Cur{_, _, _}, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Opted{_, _}:
      Unit{}
    case Walk.Record{_, Walk.Past{Walk.Cur{_, _, _}, _}, _}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Fields{_, _, _, _, Walk.Cur{_, _, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Field{_, _, _, _, _, _, _, _, Walk.Try{Walk.Cur{_, _, _}, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Miss{_, _, _, _, _, _, _, _, Walk.Skipped{Walk.Cur{_, _, _}, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Then{_, _, _, _, _, _, Walk.Out{Walk.Cur{_, _, _}, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Shut{_, _, _, Walk.Past{Walk.Cur{_, _, _}, _}}:
      (pre, Unit{})
    case Walk.Shutting{_, _, Walk.Skipped{Walk.Cur{_, _, _}, _}}:
      (pre, Unit{})
    case Walk.Again{_, _, _, _, Walk.Out{Walk.Cur{_, _, _}, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Anew{_, _, Walk.Past{Walk.Cur{_, _, _}, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Pick{_, _, _, _, Walk.Past{Walk.Cur{_, _, _}, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Picked{_, _, _, _, _, _, Walk.Out{Walk.Cur{_, _, _}, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Passed{_, _, _, Walk.Skipped{Walk.Cur{_, _, _}, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Put{_, _, Walk.Past{Walk.Cur{_, _, _}, _}}:
      (same, _) = pre
      (same, Unit{})
    case Walk.Hit{_, _, _, _, Walk.Try{Walk.Cur{_, _, _}, _}}:
      (same, _) = pre
      (same, Unit{})

# --- the values with no parts ---

# from a text the walk read: what the reader reads over it
def quoted_at(
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +left0: Nat,
  +at0: U32,
  +txt: String,
  +l: Nat,
  +a: U32,
  eq: {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))  # noqa: S003 a premise over one line
    == R.over(Read.put.str(txt, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}
) -> {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
  == R.over(Read.put(V.JStr{txt}, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)),
    R.over(Read.put.str(txt, F.top.of(pl), more), R.view(tree, l, a)),
    R.over(Read.put(V.JStr{txt}, F.top.of(pl), more), R.view(tree, l, a)), eq,
    Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, l, a)),
      Read.put.str(txt, F.top.of(pl), more), Read.put(V.JStr{txt}, F.top.of(pl), more), text_here(pl, txt, more)))

# the reader over a text where a value has to stand
def read_text(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>
) -> T.Texted(tree, F.top.of(pl), more, R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)),
  Walk.text(Walk.Cur{Held.held(tree), left0, at0})):
  T.text(tree, left0, at0, F.top.of(pl), more, opens_text(pl, more))

# the reader's part of what a text read says
def text_eq(
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +left0: Nat,
  +at0: U32,
  +txt: String,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  got: {words == Held.held(tree) : Array<U32>} &{R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0,  # noqa: S003
    at0))
    == R.over(Read.put.str(txt, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}
) -> {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
  == R.over(Read.put(V.JStr{txt}, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  (_, eq) = got
  quoted_at(tree, pl, more, left0, at0, txt, l, a, eq)

# a text
def str_claim(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  out: Walk.Out<String>,
  first: T.Texted(tree, Read.Start{}, [], R.over(Read.idle(Read.Start{}, []), R.view(tree, left0, at0)), out),
  got: @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> T.Texted(tree, F.top.of(pl), more,  # noqa: S003
    R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)), out)
) -> Done(String, tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, S.Str{}, left0, at0, v, l, a)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      (same, _) = first
      (same, Unit{})
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+txt}}:
      (same, _) = first
      (same, pl => more => (V.JStr{txt}, (Sh.reads_str(txt), (Unit{},
        _stops => text_eq(tree, pl, more, left0, at0, txt, words, l, a, got(pl, more))))))

# what a text that is one of the names says, by which it is
def one_spec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +names: List<&2, String>,
  +txt: String,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  one: Maybe<&2, String>,
  +e: {Quick.one(names, Some{txt}) == one : Maybe<&2, String>},
  got: @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> {words  # noqa: S003 a premise over one line
    == Held.held(tree) : Array<U32>} &{R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
    == R.over(Read.put.str(txt, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}
) -> Got(String, one, l, a, v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, S.One{names}, left0, at0, v, l, a)):
  match one:
    case None{}:
      Unit{}
    case Some{+value}:
      pl => more => (V.JStr{txt}, (Sh.reads_one(names, txt, value, e), (Unit{},
        _stops => text_eq(tree, pl, more, left0, at0, txt, words, l, a, got(pl, more)))))

# a text the walk took from the listed names is what the reader reads there
def one_claim(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +names: List<&2, String>,
  out: Walk.Out<String>,
  first: T.Texted(tree, Read.Start{}, [], R.over(Read.idle(Read.Start{}, []), R.view(tree, left0, at0)), out),
  got: @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> T.Texted(tree, F.top.of(pl), more,  # noqa: S003
    R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)), out)
) -> Done(String, tree, Walk.among(names, out), v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, S.One{names}, left0, at0, v, l, a)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      (same, _) = first
      (same, Unit{})
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+txt}}:
      (same, _) = first
      (same, one_spec(tree, left0, at0, names, txt, words, l, a, Quick.one(names, Some{txt}), {==}, got))

# a text of a form, as the walk took it
# what a text that is one of the names says, by which it is
def formed_spec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +form: Form.Form,
  +txt: String,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  one: Maybe<&2, String>,
  +e: {Quick.formed(form, Some{txt}) == one : Maybe<&2, String>},
  got: @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> {words  # noqa: S003 a premise over one line
    == Held.held(tree) : Array<U32>} &{R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
    == R.over(Read.put.str(txt, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}
) -> Got(String, one, l, a, v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, S.Formed{form}, left0, at0, v, l, a)):
  match one:
    case None{}:
      Unit{}
    case Some{+value}:
      pl => more => (V.JStr{txt}, (Sh.reads_formed(form, txt, value, e), (Unit{},
        _stops => text_eq(tree, pl, more, left0, at0, txt, words, l, a, got(pl, more)))))

# a text the walk took as one of a form is what the reader reads there
def formed_claim(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +form: Form.Form,
  out: Walk.Out<String>,
  first: T.Texted(tree, Read.Start{}, [], R.over(Read.idle(Read.Start{}, []), R.view(tree, left0, at0)), out),
  got: @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> T.Texted(tree, F.top.of(pl), more,  # noqa: S003
    R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)), out)
) -> Done(String, tree, Walk.formed(form, out), v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, S.Formed{form}, left0, at0, v, l, a)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      (same, _) = first
      (same, Unit{})
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+txt}}:
      (same, _) = first
      (same, formed_spec(tree, left0, at0, form, txt, words, l, a, Quick.formed(form, Some{txt}), {==}, got))

# a word's characters, and what follows them, as the reader reads them: its value
def word_read(
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +o: U32,
  +r: List<&2, U32>,
  wordy: W.Wordy(o <> r),
  +val: V.Json,
  said: {Read.word(Utf8.text(o <> r)) == Some{val} : Maybe<&2, V.Json>},
  +l: Nat,
  +a: U32,
  stops: W.Stops(R.view(tree, l, a))
) -> {R.over(Read.idle(top, more), List.append(&2, U32, o <> r, R.view(tree, l, a)))
  == R.over(Read.put(val, top, more), R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  +after = R.view(tree, l, a)
  +buf = {Octets.onto(Utf8.text(o <> r), []) : List<&2, Char>}
  +spelt = {%Equal.sym(String, Lex.text(buf), Utf8.text(o <> r), T.said_alone(Utf8.text(o <> r))) :
      {Read.word(_) == Some{val} : Maybe<&2, V.Json>}
    said : {Read.word(Lex.text(buf)) == Some{val} : Maybe<&2, V.Json>}}
  Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(top, more), List.append(&2, U32, o <> r, after)),
    R.over(Read.Read{Lex.Word{}, buf, top, more}, after), R.over(Read.put(val, top, more), after),
    W.word_open(o, r, wordy, after, top, more),
    W.word_end(buf, val, spelt, after, stops, top, more))

# --- numbers ---

# the blanks before a value, and then what is read from where they end
def past_blanks(
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +left0: Nat,
  +at0: U32,
  +l: Nat,
  +a: U32,
  -words: Array<U32>,
  +octet: U32,
  -after: Maybe<&2, V.Json>,
  blanked: R.Blanked(tree, left0, at0, top, more, Walk.Seen{words, l, a, octet}),
  here: {R.over(Read.idle(top, more), R.view(tree, l, a)) == after : Maybe<&2, V.Json>}
) -> {R.over(Read.idle(top, more), R.view(tree, left0, at0)) == after : Maybe<&2, V.Json>}:
  (_, p) = blanked
  (_, onward) = p
  Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(top, more), R.view(tree, left0, at0)),
    R.over(Read.idle(top, more), R.view(tree, l, a)), after, onward, here)

# a number's characters, read where they stand
def number_read(
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +o: U32,
  +r: List<&2, U32>,
  +l1: Nat,
  +a1: U32,
  +l: Nat,
  +a: U32,
  split: {R.view(tree, l1, a1) == List.append(&2, U32, o <> r, R.view(tree, l, a)) : List<&2, U32>},
  wordy: W.Wordy(o <> r),
  +ok: {V.num.ok(Utf8.text(o <> r)) == True{} : Bool},
  stops: W.Stops(R.view(tree, l, a))
) -> {R.over(Read.idle(F.top.of(pl), more), R.view(tree, l1, a1))
  == R.over(Read.put(V.JNum{Utf8.text(o <> r)}, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  %Equal.sym(List<&2, U32>, R.view(tree, l1, a1), List.append(&2, U32, o <> r, R.view(tree, l, a)), split) :
    {R.over(Read.idle(F.top.of(pl), more), _)
      == R.over(Read.put(V.JNum{Utf8.text(o <> r)}, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}
  word_read(tree, F.top.of(pl), more, o, r, wordy, V.JNum{Utf8.text(o <> r)}, number_word(Utf8.text(o <> r), ok),
    l, a, stops)

# what a number's octets say, where they are a number's
def num_claim(  # noqa: L001,S009 only proofs read it
  +shape: S.Shape,
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  -words1: Array<U32>,
  +octet: U32,
  leaf: String -> Maybe<&2, S.Of(shape)>,
  reads: @+txt: String -> @+v: S.Of(shape) -> @e: {leaf(txt) == Some{v} : Maybe<&2, S.Of(shape)>} ->  # noqa: S003
    Sh.Reads(shape, V.JNum{txt}, v),
  blanked: @+top: Read.Top -> @+more: List<&2, Parse.Frame> ->
    R.Blanked(tree, left0, at0, top, more, Walk.Seen{words1, l1, a1, octet}),
  out: Walk.Out<S.Of(shape)>,
  got: Nums.Numbered(S.Of(shape), tree, l1, a1, leaf, out)
) -> Done(S.Of(shape), tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, shape, left0, at0, v, l, a)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      (same, _) = got
      (same, Unit{})
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+v}}:
      (same, worded) = got
      (+o, p1) = worded
      (+r, p2) = p1
      (split, p3) = p2
      (wordy, p4) = p3
      (+ok, said) = p4
      (same, pl => more => (V.JNum{Utf8.text(o <> r)}, (reads(Utf8.text(o <> r), v, said), (Unit{},
        stops => past_blanks(tree, F.top.of(pl), more, left0, at0, l1, a1, words1, octet,
          R.over(Read.put(V.JNum{Utf8.text(o <> r)}, F.top.of(pl), more), R.view(tree, l, a)),
          blanked(F.top.of(pl), more),
          number_read(tree, pl, more, o, r, l1, a1, l, a, split, wordy, ok, stops))))))

# a whole number, from the octet after the blanks
def whole_seen(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +low: U32,
  +high: Maybe<&2, U32>,
  seen: Walk.Seen,
  first: R.Blanked(tree, left0, at0, Read.Start{}, [], seen),
  blanked: @+top: Read.Top -> @+more: List<&2, Parse.Frame> -> R.Blanked(tree, left0, at0, top, more, seen)
) -> Done(U32, tree, Walk.whole(low, high, Walk.digits(seen)), v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, S.Whole{low, high}, left0, at0, v, l, a)):
  match seen:
    case Walk.Seen{words, +l1, +a1, +octet}:
      (same, p) = first
      (here, _) = p
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Done(U32, tree, Walk.whole(low, high, Walk.digits(Walk.Seen{_, l1, a1, octet})), v => l => a =>
          @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->
            ValSpec(tree, pl, more, S.Whole{low, high}, left0, at0, v, l, a))
      %Equal.sym(U32, octet, R.seen.at(tree, l1, a1), here) :
        Done(U32, tree, Walk.whole(low, high, Walk.digits(Walk.Seen{Held.held(tree), l1, a1, _})), v => l => a =>
          @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->
            ValSpec(tree, pl, more, S.Whole{low, high}, left0, at0, v, l, a))
      num_claim(S.Whole{low, high}, tree, left0, at0, l1, a1, words, octet, txt => Quick.whole(low, high, Some{txt}),
        txt => v => e => Sh.reads_whole(low, high, txt, v, e), blanked,
        Walk.whole(low, high, Walk.digits(Walk.Seen{Held.held(tree), l1, a1, R.seen.at(tree, l1, a1)})),
        Nums.whole(low, high, tree, l1, a1))

# a signed number
def signed_seen(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +low: Maybe<&2, N.Int>,
  +high: Maybe<&2, N.Int>,
  seen: Walk.Seen,
  first: R.Blanked(tree, left0, at0, Read.Start{}, [], seen),
  blanked: @+top: Read.Top -> @+more: List<&2, Parse.Frame> -> R.Blanked(tree, left0, at0, top, more, seen)
) -> Done(N.Int, tree, Walk.signed(low, high, seen), v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, S.Signed{low, high}, left0, at0, v, l, a)):
  match seen:
    case Walk.Seen{words, +l1, +a1, +octet}:
      (same, p) = first
      (here, _) = p
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Done(N.Int, tree, Walk.signed(low, high, Walk.Seen{_, l1, a1, octet}), v => l => a =>
          @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->
            ValSpec(tree, pl, more, S.Signed{low, high}, left0, at0, v, l, a))
      %Equal.sym(U32, octet, R.seen.at(tree, l1, a1), here) :
        Done(N.Int, tree, Walk.signed(low, high, Walk.Seen{Held.held(tree), l1, a1, _}), v => l => a =>
          @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->
            ValSpec(tree, pl, more, S.Signed{low, high}, left0, at0, v, l, a))
      num_claim(S.Signed{low, high}, tree, left0, at0, l1, a1, words, octet,
        txt => Quick.signed(low, high, Some{txt}), txt => v => e => Sh.reads_signed(low, high, txt, v, e), blanked,
        Walk.signed(low, high, Walk.Seen{Held.held(tree), l1, a1, R.seen.at(tree, l1, a1)}),
        Nums.signed(low, high, tree, l1, a1))

# a decimal, from the octet where it has to start
def decimal_seen(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  seen: Walk.Seen,
  first: R.Blanked(tree, left0, at0, Read.Start{}, [], seen),
  blanked: @+top: Read.Top -> @+more: List<&2, Parse.Frame> -> R.Blanked(tree, left0, at0, top, more, seen)
) -> Done(S.Decimal, tree, Walk.decimal(seen), v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, S.Dec{}, left0, at0, v, l, a)):
  match seen:
    case Walk.Seen{words, +l1, +a1, +octet}:
      (same, p) = first
      (here, _) = p
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Done(S.Decimal, tree, Walk.decimal(Walk.Seen{_, l1, a1, octet}), v => l => a =>
          @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, S.Dec{}, left0, at0, v, l, a))
      %Equal.sym(U32, octet, R.seen.at(tree, l1, a1), here) :
        Done(S.Decimal, tree, Walk.decimal(Walk.Seen{Held.held(tree), l1, a1, _}), v => l => a =>
          @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, S.Dec{}, left0, at0, v, l, a))
      num_claim(S.Dec{}, tree, left0, at0, l1, a1, words, octet, txt => Quick.decimal(Some{txt}),
        txt => v => e => Sh.reads_dec(txt, v, e), blanked,
        Walk.decimal(Walk.Seen{Held.held(tree), l1, a1, R.seen.at(tree, l1, a1)}),
        Nums.decimal(tree, l1, a1))

# --- carrying a result along ---

# what is so of a value stays so of it
def done_map(  # noqa: L001 only proofs read it
  -A: Data,
  +tree: Held.Tree,
  out: Walk.Out<A>,
  -one: A -> Nat -> U32 -> Type,
  -two: A -> Nat -> U32 -> Type,
  each: @+v: A -> @+l: Nat -> @+a: U32 -> one(v, l, a) -> two(v, l, a),
  done: Done(A, tree, out, one)
) -> Done(A, tree, out, two):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      done
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+v}}:
      (same, s) = done
      (same, each(v, l, a, s))

def out.words(-A: Data, out: Walk.Out<A>) -> Array<U32>:
  match out:
    case Walk.Out{Walk.Cur{words, _, _}, _}:
      words

# the words a walk's result has are the tree's
def words_of(  # noqa: L001 only proofs read it
  -A: Data,
  +tree: Held.Tree,
  out: Walk.Out<A>,
  -spec: A -> Nat -> U32 -> Type,
  done: Done(A, tree, out, spec)
) -> Words(tree, out.words(A, out)):
  match out:
    case Walk.Out{Walk.Cur{words, l, a}, got}:
      (same, _) = done
      same

# --- a token, from before the blanks ---

# BackCur
def BackCur(+tree: Held.Tree, +left: Nat, +at: U32, st: Walk.Cur) -> Type:  # noqa: L001 only proofs read it
  match st:
    case Walk.Cur{_, +l, +a}:
      W.Stops(R.view(tree, l, a)) -> W.Stops(R.view(tree, left, at))

# BackAt
def BackAt(+tree: Held.Tree, +left: Nat, +at: U32, st: Walk.Cur, ok: Bool) -> Type:  # noqa: L001 only proofs read it
  match ok:
    case True{}:
      Unit
    case False{}:
      BackCur(tree, left, at, st)

# what ends a word after the blanks ends it before them, where a token was
# looked for and not found
def Back(+tree: Held.Tree, +left: Nat, +at: U32, past: Walk.Past) -> Type:  # noqa: L001 only proofs read it
  match past:
    case Walk.Past{st, ok}:
      BackAt(tree, left, at, st, ok)

# a reading that stops past the blanks stops from before them too
def back_on(  # noqa: L001 only proofs read it
  same: Bool,
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +left: Nat,
  -words: Array<U32>,
  +at: U32,
  back: W.Stops(R.view(tree, left, at)) -> W.Stops(R.view(tree, left0, at0))
) -> Back(tree, left0, at0, Walk.pass.on(same, left, words, at)):
  match same left:
    case True{} 0n:
      Unit{}
    case True{} 1n+_:
      Unit{}
    case False{} _:
      back

# the same, from the octet the blanks ended at
def back_seen(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +want: U32,
  seen: Walk.Seen,
  back: M.Ends(tree, seen) -> W.Stops(R.view(tree, left, at))
) -> Back(tree, left, at, Walk.token.on(seen, want)):
  match seen:
    case Walk.Seen{words, +l, +a, +octet}:
      back_on(U32.is_eq(Walk.punct(Read.kind(octet)), want), tree, left, at, l, words, a, back)

# looking for a token loses no stop: past the blanks or at them
def back_token(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +want: U32
) -> Back(tree, left, at, Walk.token(Walk.Cur{Held.held(tree), left, at}, want)):
  back_seen(tree, left, at, want, Walk.next(Walk.Cur{Held.held(tree), left, at}),
    ends => M.stops_back(tree, left, at, ends))

# --- null and a value that may be ---

# what a value says of `null`, when it says what is so of its octets
def nulls_through(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +l: Nat,
  +a: U32,
  +json: V.Json,
  +b: Bool,
  +octet: {U32.is_eq(R.seen.at(tree, l, a), 110) == b : Bool},
  rested: @n: {U32.is_eq(R.seen.at(tree, l, a), 110) == True{} :
    Bool} ->{Bool.or(Walk.blank(Read.kind(R.seen.at(tree, left, at))), U32.is_eq(R.seen.at(tree, left, at), 110))
    == True{} : Bool},
  says: NullSays(json, b)
) -> Nulls(tree, left, at, json):
  match json:
    case V.JNull{}:
      rested(Equal.trans(Bool, U32.is_eq(R.seen.at(tree, l, a), 110), b, True{}, octet, says))
    case V.JBool{_}:
      Unit{}
    case V.JNum{_}:
      Unit{}
    case V.JStr{_}:
      Unit{}
    case V.JArr{_}:
      Unit{}
    case V.JObj{_}:
      Unit{}
    case V.JNil{}:
      Unit{}
    case V.JCons{_, _}:
      Unit{}
    case V.JPair{_, _, _}:
      Unit{}
    case V.JSpan{_, _}:
      Unit{}
    case V.JBind{_, _, _, _}:
      Unit{}

# a value whose first octet is no blank and no `n` is not null
def not_null(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +json: V.Json,
  blank: {Walk.blank(Read.kind(R.seen.at(tree, left, at))) == False{} : Bool},
  other: {U32.is_eq(R.seen.at(tree, left, at), 110) == False{} : Bool},
  nulls: Nulls(tree, left, at, json)
) -> {Check.is_null(json) == False{} : Bool}:
  match json:
    case V.JNull{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(
        Equal.trans(Bool, False{}, U32.is_eq(R.seen.at(tree, left, at), 110), True{},
          Equal.sym(Bool, U32.is_eq(R.seen.at(tree, left, at), 110), False{}, other),
          %blank : {Bool.or(_, U32.is_eq(R.seen.at(tree, left, at), 110)) == True{} : Bool}
          nulls)))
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

# `null` where it stands
def null_word(
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +l: Nat,
  +a: U32,
  split: {R.view(tree, left, at) == List.append(&2, U32, M.codes("null"), R.view(tree, l, a)) : List<&2, U32>},
  stops: W.Stops(R.view(tree, l, a))
) -> {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left, at))
  == R.over(Read.put(V.JNull{}, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  %Equal.sym(List<&2, U32>, R.view(tree, left, at), List.append(&2, U32, M.codes("null"), R.view(tree, l, a)), split) :
    {R.over(Read.idle(F.top.of(pl), more), _)
      == R.over(Read.put(V.JNull{}, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}
  word_read(tree, F.top.of(pl), more, 110, [117, 108, 108],
    ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), V.JNull{}, {==},
    l, a, stops)

# the octets of a word that stands there
def split_of(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +l: Nat,
  +a: U32,
  +want: String,
  both: {R.view(tree, left, at) == List.append(&2, U32, M.codes(want), R.view(tree, l, a)) : List<&2,  # noqa: S003
    U32>} &
    Facts.Plain(M.codes(want))
) -> {R.view(tree, left, at) == List.append(&2, U32, M.codes(want), R.view(tree, l, a)) : List<&2, U32>}:
  (split, _) = both
  split

# a `null` the walk took is what the reader reads for no value
def null_done(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  +_b: Bool,
  past: Walk.Past,
  word: M.Worded(tree, left, at, "null", past)
) -> Done(Maybe<&2, S.Of(of)>, tree, Walk.null(S.Of(of), past), v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> NullSpec(tree, pl, more, of, True{}, left, at, v, l, a)):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, _) = word
      (same, Unit{})
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (same, p) = word
      (same, pl => more => (V.JNull{}, (Sh.reads_null(of), ({==},
        stops => null_word(tree, pl, more, left, at, l, a, split_of(tree, left, at, l, a, "null", p({==})), stops)))))

# `null` that stands here
def null_claim(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32
) -> Done(Maybe<&2, S.Of(of)>, tree, Walk.null(S.Of(of), Walk.lit("null", Walk.Cur{Held.held(tree), left, at})),
  v => l => a => @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->
  NullSpec(tree, pl, more, of, True{}, left, at, v, l, a)):
  %Equal.sym(Walk.Seen, Walk.look.in(left, Held.held(tree), at),
      Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)}, Nums.looked(tree, left, at)) :
    Done(Maybe<&2, S.Of(of)>, tree, Walk.null(S.Of(of), Walk.lit.go("null", _, True{})), v => l => a =>
      @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> NullSpec(tree, pl, more, of, True{}, left, at, v, l, a))
  null_done(tree, of, left, at, True{},
    Walk.lit.go("null", Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)}, True{}),
    M.lit.on("null", tree, left, at))

# what is no null says nothing of `null`
def says_false(+json: V.Json, no: {Check.is_null(json) == False{} : Bool}) -> NullSays(json, False{}):  # noqa: L001
  match json:
    case V.JNull{}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(
        Equal.sym(Bool, True{}, False{}, no)))
    case V.JBool{_}:
      Unit{}
    case V.JNum{_}:
      Unit{}
    case V.JStr{_}:
      Unit{}
    case V.JArr{_}:
      Unit{}
    case V.JObj{_}:
      Unit{}
    case V.JNil{}:
      Unit{}
    case V.JCons{_, _}:
      Unit{}
    case V.JPair{_, _, _}:
      Unit{}
    case V.JSpan{_, _}:
      Unit{}
    case V.JBind{_, _, _, _}:
      Unit{}

# a value that is there is read as a value that may be
def just_spec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  +value: S.Of(of),
  +l: Nat,
  +a: U32,
  blank: {Walk.blank(Read.kind(R.seen.at(tree, left, at))) == False{} : Bool},
  other: {U32.is_eq(R.seen.at(tree, left, at), 110) == False{} : Bool},
  spec: ValSpec(tree, pl, more, of, left, at, value, l, a)
) -> NullSpec(tree, pl, more, of, False{}, left, at, Some{value}, l, a):
  (+json, p) = spec
  (reads, p2) = p
  (nulls, chain) = p2
  +no = {not_null(tree, left, at, json, blank, other, nulls) : {Check.is_null(json) == False{} : Bool}}
  (json, (Sh.reads_some(of, json, value, no, reads), (says_false(json, no), chain)))

# no `null` here: the value itself
def just_claim(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  +blank: {Walk.blank(Read.kind(R.seen.at(tree, left, at))) == False{} : Bool},
  +other: {U32.is_eq(R.seen.at(tree, left, at), 110) == False{} : Bool},
  out: Walk.Out<S.Of(of)>,
  done: Done(S.Of(of), tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,  # noqa: S003 a premise over one line
    Parse.Frame> -> ValSpec(tree, pl, more, of, left, at, v, l, a))
) -> Done(Maybe<&2, S.Of(of)>, tree, Walk.just(S.Of(of), out), v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> NullSpec(tree, pl, more, of, False{}, left, at, v, l, a)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      done
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+v}}:
      (same, spec) = done
      (same, pl => more => just_spec(tree, pl, more, of, left, at, v, l, a, blank, other, spec(pl, more)))

# a value that may be null, from the octet after the blanks
def Opted(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  out: Walk.Out<Maybe<&2, S.Of(of)>>
) -> Type:
  Done(Maybe<&2, S.Of(of)>, tree, out, v => l => a =>
    @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, S.Opt{of}, left, at, v, l, a))

# what was said of a value that may be is said of its shape
def opt_spec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +b: Bool,
  +value: Maybe<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  -words: Array<U32>,
  +octet: U32,
  +b_is: {U32.is_eq(R.seen.at(tree, l1, a1), 110) == b : Bool},
  rested: @n: {U32.is_eq(R.seen.at(tree, l1, a1), 110) == True{} :
    Bool} ->{Bool.or(Walk.blank(Read.kind(R.seen.at(tree, left, at))), U32.is_eq(R.seen.at(tree, left, at), 110))
    == True{} : Bool},
  blanked: R.Blanked(tree, left, at, F.top.of(pl), more, Walk.Seen{words, l1, a1, octet}),
  spec: NullSpec(tree, pl, more, of, b, l1, a1, value, l, a)
) -> ValSpec(tree, pl, more, S.Opt{of}, left, at, value, l, a):
  (+json, p) = spec
  (reads, p2) = p
  (says, chain) = p2
  (json, (reads, (nulls_through(tree, left, at, l1, a1, json, b, b_is, rested, says),
    stops => past_blanks(tree, F.top.of(pl), more, left, at, l1, a1, words, octet,
      R.over(Read.put(json, F.top.of(pl), more), R.view(tree, l, a)), blanked, chain(stops)))))

# the walk's result for a value that may be, said of its shape
def opt_done(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +b: Bool,
  -words: Array<U32>,
  +octet: U32,
  +b_is: {U32.is_eq(R.seen.at(tree, l1, a1), 110) == b : Bool},
  rested: @n: {U32.is_eq(R.seen.at(tree, l1, a1), 110) == True{} :
    Bool} ->{Bool.or(Walk.blank(Read.kind(R.seen.at(tree, left, at))), U32.is_eq(R.seen.at(tree, left, at), 110))
    == True{} : Bool},
  blanked: @+top: Read.Top -> @+more: List<&2, Parse.Frame> ->
    R.Blanked(tree, left, at, top, more, Walk.Seen{words, l1, a1, octet}),
  out: Walk.Out<Maybe<&2, S.Of(of)>>,
  done: Done(Maybe<&2, S.Of(of)>, tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,
    Parse.Frame> -> NullSpec(tree, pl, more, of, b, l1, a1, v, l, a))
) -> Opted(tree, of, left, at, out):
  done_map(Maybe<&2, S.Of(of)>, tree, out,
    v => l => a => @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> NullSpec(tree, pl, more, of, b, l1, a1, v, l, a),
    v => l => a => @+pl: F.Place -> @+more: List<&2, Parse.Frame>
      -> ValSpec(tree, pl, more, S.Opt{of}, left, at, v, l, a),
    v => l => a => spec => pl => more => opt_spec(tree, pl, more, of, left, at, l1, a1, b, v, l, a, words, octet,
      b_is, rested, blanked(F.top.of(pl), more), spec(pl, more)),
    done)

# --- a named shape ---

# a shape's name changes nothing of what is read
def named_spec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +name: String,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  +value: S.Of(of),
  +l: Nat,
  +a: U32,
  spec: ValSpec(tree, pl, more, of, left, at, value, l, a)
) -> ValSpec(tree, pl, more, S.Named{name, of}, left, at, value, l, a):
  (+json, p) = spec
  (reads, p2) = p
  (json, (Sh.reads_named(name, of, json, value, reads), p2))

# so the walk's result for the shape is one for the named shape
def named_done(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Of(of)>,
  done: Done(S.Of(of), tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,  # noqa: S003 a premise over one line
    Parse.Frame> -> ValSpec(tree, pl, more, of, left, at, v, l, a))
) -> Done(S.Of(of), tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, S.Named{name, of}, left, at, v, l, a)):
  done_map(S.Of(of), tree, out,
    v => l => a => @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, of, left, at, v, l, a),
    v => l => a => @+pl: F.Place -> @+more: List<&2, Parse.Frame>
      -> ValSpec(tree, pl, more, S.Named{name, of}, left, at, v, l, a),
    v => l => a => spec => pl => more => named_spec(tree, pl, more, name, of, left, at, v, l, a, spec(pl, more)),
    done)

def flag.text(value: Bool) -> String:
  match value:
    case True{}:
      "true"
    case False{}:
      "false"

# --- flags ---

# a flag's word where it stands
def flag_word(
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +value: Bool,
  +left: Nat,
  +at: U32,
  +l: Nat,
  +a: U32,
  split: {R.view(tree, left, at) == List.append(&2, U32, M.codes(flag.text(value)), R.view(tree, l, a)) :
    List<&2,
    U32>},
  stops: W.Stops(R.view(tree, l, a))
) -> {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left, at))
  == R.over(Read.put(V.JBool{value}, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  match value:
    case True{}:
      %Equal.sym(List<&2, U32>, R.view(tree, left, at),
          List.append(&2, U32, M.codes("true"), R.view(tree, l, a)), split) :
        {R.over(Read.idle(F.top.of(pl), more), _)
          == R.over(Read.put(V.JBool{True{}}, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}
      word_read(tree, F.top.of(pl), more, 116, [114, 117, 101],
        ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), V.JBool{True{}}, {==}, l, a, stops)
    case False{}:
      %Equal.sym(List<&2, U32>, R.view(tree, left, at),
          List.append(&2, U32, M.codes("false"), R.view(tree, l, a)), split) :
        {R.over(Read.idle(F.top.of(pl), more), _)
          == R.over(Read.put(V.JBool{False{}}, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}
      word_read(tree, F.top.of(pl), more, 102, [97, 108, 115, 101],
        ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))), V.JBool{False{}},
        {==}, l, a, stops)

# where a `true` or a `false` leaves the reading
def Flagged(+tree: Held.Tree, +left0: Nat, +at0: U32, out: Walk.Out<Bool>) -> Type:  # noqa: L001 only proofs read it
  Done(Bool, tree, out, v => l => a =>
    @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, S.Flag{}, left0, at0, v, l, a))

# what the word that was looked for leaves
def flag_done(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +value: Bool,
  -words: Array<U32>,
  +octet: U32,
  blanked: @+top: Read.Top -> @+more: List<&2, Parse.Frame> ->  # noqa: S003 a premise over one line
    R.Blanked(tree, left0, at0, top, more, Walk.Seen{words, l1, a1, octet}),
  past: Walk.Past,
  word: M.Worded(tree, l1, a1, flag.text(value), past)
) -> Flagged(tree, left0, at0, Walk.flag.of(past, value)):
  match past:
    case Walk.Past{Walk.Cur{words2, +l, +a}, False{}}:
      (same, _) = word
      (same, Unit{})
    case Walk.Past{Walk.Cur{words2, +l, +a}, True{}}:
      (same, p) = word
      (same, pl => more => (V.JBool{value}, (Sh.reads_flag(value), (Unit{},
        stops => past_blanks(tree, F.top.of(pl), more, left0, at0, l1, a1, words, octet,
          R.over(Read.put(V.JBool{value}, F.top.of(pl), more), R.view(tree, l, a)), blanked(F.top.of(pl), more),
          flag_word(tree, pl, more, value, l1, a1, l, a,
            split_of(tree, l1, a1, l, a, flag.text(value), p({==})), stops))))))

# the rest of a `true` or a `false`, after its first letter
def flag_on(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +value: Bool,
  -words: Array<U32>,
  +octet: U32,
  blanked: @+top: Read.Top -> @+more: List<&2, Parse.Frame> ->  # noqa: S003 a premise over one line
    R.Blanked(tree, left0, at0, top, more, Walk.Seen{words, l1, a1, octet})
) -> Flagged(tree, left0, at0, Walk.flag.on(value, Walk.Cur{Held.held(tree), l1, a1})):
  match value:
    case True{}:
      %Equal.sym(Walk.Seen, Walk.look.in(l1, Held.held(tree), a1),
          Walk.Seen{Held.held(tree), l1, a1, R.seen.at(tree, l1, a1)}, Nums.looked(tree, l1, a1)) :
        Flagged(tree, left0, at0, Walk.flag.of(Walk.lit.go("true", _, True{}), True{}))
      flag_done(tree, left0, at0, l1, a1, True{}, words, octet, blanked,
        Walk.lit.go("true", Walk.Seen{Held.held(tree), l1, a1, R.seen.at(tree, l1, a1)}, True{}),
        M.lit.on("true", tree, l1, a1))
    case False{}:
      %Equal.sym(Walk.Seen, Walk.look.in(l1, Held.held(tree), a1),
          Walk.Seen{Held.held(tree), l1, a1, R.seen.at(tree, l1, a1)}, Nums.looked(tree, l1, a1)) :
        Flagged(tree, left0, at0, Walk.flag.of(Walk.lit.go("false", _, True{}), False{}))
      flag_done(tree, left0, at0, l1, a1, False{}, words, octet, blanked,
        Walk.lit.go("false", Walk.Seen{Held.held(tree), l1, a1, R.seen.at(tree, l1, a1)}, True{}),
        M.lit.on("false", tree, l1, a1))

# a flag, from the octet after the blanks
def flag_seen(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  seen: Walk.Seen,
  first: R.Blanked(tree, left0, at0, Read.Start{}, [], seen),
  blanked: @+top: Read.Top -> @+more: List<&2, Parse.Frame> -> R.Blanked(tree, left0, at0, top, more, seen)
) -> Flagged(tree, left0, at0, Walk.flag(seen)):
  match seen:
    case Walk.Seen{words, +l1, +a1, +octet}:
      (same, _) = first
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Flagged(tree, left0, at0, Walk.flag.on(U32.is_eq(octet, 116), Walk.Cur{_, l1, a1}))
      flag_on(tree, left0, at0, l1, a1, U32.is_eq(octet, 116), words, octet, blanked)

# --- arrays ---

# the reader in an array takes a value and waits for what follows it
def item_taken(
  +json: V.Json,
  +before: V.Json,
  +more: List<&2, Parse.Frame>
) -> {Read.put(json, F.top.of(F.Item{before}), more) == arr_at(V.JCons{json, before}, Parse.SComma{},
  more) : Read.Read}:
  {==}

# OpenedAt
def OpenedAt(+tree: Held.Tree, +left0: Nat, +at0: U32, open: Bool, empty: Bool, +l: Nat, +a: U32) ->  # noqa: L001,S003
  Type:
  match open empty:
    case True{} True{}:
      @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->
        {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
          == R.over(Read.put.closed(V.JArr{V.JNil{}}, F.under(pl, more)), R.view(tree, l, a)) : Maybe<&2, V.Json>}
    case True{} False{}:
      @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->
        {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
          == R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)), R.view(tree, l, a)) : Maybe<&2, V.Json>}
    case False{} _:
      Unit

# a `[` was passed, and a `]` when the array ends at once
def Opened(+tree: Held.Tree, +left0: Nat, +at0: U32, arr: Walk.Arr) -> Type:  # noqa: L001 only proofs read it
  match arr:
    case Walk.Arr{Walk.Cur{words, +l, +a}, +open, +empty}:
      Words(tree, words) & OpenedAt(tree, left0, at0, open, empty, l, a)

# the two parts of what a token says
def words_of_token(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  -before: Read.Read,
  -after: Read.Read,
  both: {words == Held.held(tree) : Array<U32>} &{R.over(before, R.view(tree, left0, at0))  # noqa: S003
    == R.over(after, R.view(tree, l, a)) : Maybe<&2, V.Json>}
) -> Words(tree, words):
  (same, _) = both
  same

# the reading a token says it leaves, without its words
def token_eq(
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  -before: Read.Read,
  -after: Read.Read,
  both: {words == Held.held(tree) : Array<U32>} &{R.over(before, R.view(tree, left0, at0))  # noqa: S003
    == R.over(after, R.view(tree, l, a)) : Maybe<&2, V.Json>}
) -> {R.over(before, R.view(tree, left0, at0)) == R.over(after, R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  (_, eq) = both
  eq

# a `]` at once after the `[`
def opened_empty(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  first: @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->{R.over(Read.idle(F.top.of(pl), more),  # noqa: S003
    R.view(tree, left0, at0)) == R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)),
    R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  past: Walk.Past,
  nil: R.Tokened(tree, l1, a1, Read.Open{Parse.FArr{V.JNil{}, Parse.SValue{}}}, [], 2, past),
  tokened: @+more: List<&2, Parse.Frame> -> R.Tokened(tree, l1, a1, Read.Open{Parse.FArr{V.JNil{}, Parse.SValue{}}},
    more, 2, past)
) -> Opened(tree, left0, at0, Walk.arr.empty(past)):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (words_of_token(tree, l1, a1, words, l, a, arr_at(V.JNil{}, Parse.SValue{}, []),
        Read.put.closed(V.JArr{V.JNil{}}, []), nil),
        pl => more => Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)),
          R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)), R.view(tree, l1, a1)),
          R.over(Read.put.closed(V.JArr{V.JNil{}}, F.under(pl, more)), R.view(tree, l, a)), first(pl, more),
          token_eq(tree, l1, a1, words, l, a, arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)),
            Read.put.closed(V.JArr{V.JNil{}}, F.under(pl, more)), tokened(F.under(pl, more)))))
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (words_of_token(tree, l1, a1, words, l, a, arr_at(V.JNil{}, Parse.SValue{}, []),
        arr_at(V.JNil{}, Parse.SValue{}, []), nil),
        pl => more => Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)),
          R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)), R.view(tree, l1, a1)),
          R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)), R.view(tree, l, a)), first(pl, more),
          token_eq(tree, l1, a1, words, l, a, arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)),
            arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)), tokened(F.under(pl, more)))))

# from the octet after the `[` and its blanks
def opened_seen(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  first: @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->{R.over(Read.idle(F.top.of(pl), more),  # noqa: S003
    R.view(tree, left0, at0)) == R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)),
    R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  seen: Walk.Seen,
  nil: R.Tokened(tree, l1, a1, Read.Open{Parse.FArr{V.JNil{}, Parse.SValue{}}}, [], 2, Walk.token.on(seen, 2)),
  tokened: @+more: List<&2, Parse.Frame> -> R.Tokened(tree, l1, a1, Read.Open{Parse.FArr{V.JNil{}, Parse.SValue{}}},
    more, 2, Walk.token.on(seen, 2))
) -> Opened(tree, left0, at0, Walk.arr.first(seen)):
  match seen:
    case Walk.Seen{words, +l, +a, +octet}:
      opened_empty(tree, left0, at0, l1, a1, first,
        Walk.pass.on(U32.is_eq(Walk.punct(Read.kind(octet)), 2), l, words, a), nil, tokened)

# a `[` takes the reading to where the first item has to stand
def open_first(
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +l1: Nat,
  +a1: U32,
  -words: Array<U32>,
  eq: {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))  # noqa: S003 a premise over one line
    == R.over(R.passed(1, F.top.of(pl), more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>}
) -> {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
  == R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)), R.view(tree, l1, a1)) : Maybe<&2, V.Json>}:
  Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)),
    R.over(R.passed(1, F.top.of(pl), more), R.view(tree, l1, a1)),
    R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)), R.view(tree, l1, a1)), eq,
    Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, l1, a1)),
      R.passed(1, F.top.of(pl), more), arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)), opens_arr(pl, more)))

# after a `[` was looked for
def opened_past(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  past: Walk.Past,
  start: R.Tokened(tree, left0, at0, Read.Start{}, [], 1, past),
  tokened: @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> R.Tokened(tree, left0, at0, F.top.of(pl), more, 1, past)
) -> Opened(tree, left0, at0, Walk.arr(past)):
  match past:
    case Walk.Past{Walk.Cur{words, +l1, +a1}, False{}}:
      (words_of_token(tree, left0, at0, words, l1, a1, Read.idle(Read.Start{}, []),
        Read.idle(Read.Start{}, []), start), Unit{})
    case Walk.Past{Walk.Cur{words, +l1, +a1}, True{}}:
      +same = {words_of_token(tree, left0, at0, words, l1, a1, Read.idle(Read.Start{}, []),
        R.passed(1, Read.Start{}, []), start)
        : {words == Held.held(tree) : Array<U32>}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Opened(tree, left0, at0, Walk.arr.first(Walk.next(Walk.Cur{_, l1, a1})))
      opened_seen(tree, left0, at0, l1, a1,
        pl => more => open_first(tree, left0, at0, pl, more, l1, a1, words,
          token_eq(tree, left0, at0, words, l1, a1, Read.idle(F.top.of(pl), more),
            R.passed(1, F.top.of(pl), more), tokened(pl, more))),
        Walk.next(Walk.Cur{Held.held(tree), l1, a1}),
        R.token_ok(tree, l1, a1, Read.Open{Parse.FArr{V.JNil{}, Parse.SValue{}}}, [], 2, {==}),
        more => R.token_ok(tree, l1, a1, Read.Open{Parse.FArr{V.JNil{}, Parse.SValue{}}}, more, 2, {==}))

# what looking for a `[` and then a `]` says
def opened(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32
) -> Opened(tree, left0, at0, Walk.arr(Walk.token(Walk.Cur{Held.held(tree), left0, at0}, 1))):
  opened_past(tree, left0, at0, Walk.token(Walk.Cur{Held.held(tree), left0, at0}, 1),
    R.token_ok(tree, left0, at0, Read.Start{}, [], 1, {==}),
    pl => more => R.token_ok(tree, left0, at0, F.top.of(pl), more, 1, {==}))

# what an array's cells are, once closed
def closed_items(
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +js: List<&2, V.Json>
) -> {arr_done(V.JNil{}, js, F.under(pl, more)) == Read.put(V.JArr{Sh.cells(js)}, F.top.of(pl), more) : Read.Read}:
  %Equal.sym(V.Json, V.reverse(Sh.stack(js, V.JNil{}), V.JNil{}), Sh.cells(js), Sh.stack_cells(js)) :
    {Read.put.closed(V.JArr{_}, F.under(pl, more)) == Read.put(V.JArr{Sh.cells(js)}, F.top.of(pl), more) : Read.Read}
  closed_here(pl, V.JArr{Sh.cells(js)}, more)

# what a list's walk says of the values it took
def Many(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  out: Walk.Out<List<&2, S.Of(of)>>
) -> Type:
  Done(List<&2, S.Of(of)>, tree, out, v => l => a =>
    @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, S.Many{of}, left0, at0, v, l, a))

# an array that ended at once
def many_empty(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +l1: Nat,
  +a1: U32,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  first: {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))  # noqa: S003 a premise over one line
    == R.over(Read.put.closed(V.JArr{V.JNil{}}, F.under(pl, more)), R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  spec: {values == [] : List<&2, S.Of(of)>} & {l == l1 : Nat} & {a == a1 : U32}
) -> ValSpec(tree, pl, more, S.Many{of}, left0, at0, values, l, a):
  (none, p) = spec
  (el, ea) = p
  %Equal.sym(List<&2, S.Of(of)>, values, [], none) : ValSpec(tree, pl, more, S.Many{of}, left0, at0, _, l, a)
  %Equal.sym(Nat, l, l1, el) : ValSpec(tree, pl, more, S.Many{of}, left0, at0, [], _, a)
  %Equal.sym(U32, a, a1, ea) : ValSpec(tree, pl, more, S.Many{of}, left0, at0, [], l1, _)
  (V.JArr{Sh.cells([])}, (Sh.reads_many(of, [], [], Sh.turns_nil(of, of)), (Unit{},
    _stops => Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)),
      R.over(Read.put.closed(V.JArr{V.JNil{}}, F.under(pl, more)), R.view(tree, l1, a1)),
      R.over(Read.put(V.JArr{V.JNil{}}, F.top.of(pl), more), R.view(tree, l1, a1)), first,
      Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, l1, a1)),
        Read.put.closed(V.JArr{V.JNil{}}, F.under(pl, more)), Read.put(V.JArr{V.JNil{}}, F.top.of(pl), more),
        closed_here(pl, V.JArr{V.JNil{}}, more))))))

# what was said of a list's items, said of the list
def many_json(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +l1: Nat,
  +a1: U32,
  +values: List<&2, S.Of(of)>,
  +vs: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  same: {values == List.append(&2, S.Of(of), [], vs) : List<&2, S.Of(of)>},
  first: {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))  # noqa: S003 a premise over one line
    == R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)), R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  on: Onward(tree, of, l1, a1, vs, l, a, F.under(pl, more), V.JNil{}, Parse.SValue{})
) -> ValSpec(tree, pl, more, S.Many{of}, left0, at0, values, l, a):
  (+js, p) = on
  (all, items) = p
  %Equal.sym(List<&2, S.Of(of)>, values, vs, same) : ValSpec(tree, pl, more, S.Many{of}, left0, at0, _, l, a)
  (V.JArr{Sh.cells(js)}, (Sh.reads_many(of, js, vs, all), (Unit{},
    _stops => Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)),
      R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)), R.view(tree, l1, a1)),
      R.over(Read.put(V.JArr{Sh.cells(js)}, F.top.of(pl), more), R.view(tree, l, a)), first,
      Equal.trans(Maybe<&2, V.Json>, R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)), R.view(tree, l1, a1)),
        R.over(arr_done(V.JNil{}, js, F.under(pl, more)), R.view(tree, l, a)),
        R.over(Read.put(V.JArr{Sh.cells(js)}, F.top.of(pl), more), R.view(tree, l, a)),
        items,
        Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, l, a)),
          arr_done(V.JNil{}, js, F.under(pl, more)), Read.put(V.JArr{Sh.cells(js)}, F.top.of(pl), more),
          closed_items(pl, more, js)))))))

# an array with items
def many_items(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  first: @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->{R.over(Read.idle(F.top.of(pl), more),  # noqa: S003
    R.view(tree, left0, at0)) == R.over(arr_at(V.JNil{}, Parse.SValue{}, F.under(pl, more)),
    R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  spec: ItemsSpec(tree, of, l1, a1, [], values, l, a)
) -> @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->
  ValSpec(tree, pl, more, S.Many{of}, left0, at0, values, l, a):
  (+vs, p) = spec
  (same, on) = p
  pl => more => many_json(tree, of, left0, at0, pl, more, l1, a1, values, vs, l, a, same, first(pl, more),
    on(F.under(pl, more), V.JNil{}))

# the same, by whether the list was empty
def many_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  open: Bool,
  empty: Bool,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  at: OpenedAt(tree, left0, at0, open, empty, l1, a1),
  spec: {open == True{} : Bool} & OpenSpec(tree, empty, of, l1, a1, values, l, a)
) -> @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->
  ValSpec(tree, pl, more, S.Many{of}, left0, at0, values, l, a):
  match open empty:
    case False{} _:
      (no, _) = spec
      pl => more => Empty.absurd(ValSpec(tree, pl, more, S.Many{of}, left0, at0, values, l, a),
        Bools.impossible(no))
    case True{} True{}:
      (_, s) = spec
      pl => more => many_empty(tree, of, left0, at0, pl, more, l1, a1, values, l, a, at(pl, more), s)
    case True{} False{}:
      (_, s) = spec
      many_items(tree, of, left0, at0, l1, a1, values, l, a, at, s)

# an array, from what `arr` saw
def many_done(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  arr: Walk.Arr,
  opened: Opened(tree, left0, at0, arr),
  out: Walk.Out<List<&2, S.Of(of)>>,
  done: Claim(tree, Walk.Open{of, arr}, out)
) -> Many(tree, of, left0, at0, out):
  match arr:
    case Walk.Arr{Walk.Cur{words, +l1, +a1}, +open, +empty}:
      (_, at) = opened
      done_map(List<&2, S.Of(of)>, tree, out,
        v => l => a => {open == True{} : Bool} & OpenSpec(tree, empty, of, l1, a1, v, l, a),
        v => l => a => @+pl: F.Place -> @+more: List<&2, Parse.Frame>
          -> ValSpec(tree, pl, more, S.Many{of}, left0, at0, v, l, a),
        v => l => a => spec => many_at(tree, of, left0, at0, l1, a1, open, empty, v, l, a, at, spec), done)

# the items after one that was read, to the reader
def Itemed(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +acc: List<&2, S.Of(of)>,
  out: Walk.Out<List<&2, S.Of(of)>>
) -> Type:
  Done(List<&2, S.Of(of)>, tree, out, v => l => a => ItemsSpec(tree, of, left0, at0, acc, v, l, a))

# what a list's walk says once some items are behind it
def Aftered(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +acc: List<&2, S.Of(of)>,
  out: Walk.Out<List<&2, S.Of(of)>>
) -> Type:
  Done(List<&2, S.Of(of)>, tree, out, v => l => a => AfterSpec(tree, of, left0, at0, acc, v, l, a))

# an item that was read goes in front of those read before it
def is_some(-A: Data, got: Maybe<&2, A>) -> Bool:  # noqa: L001 only proofs read it
  match got:
    case None{}:
      False{}
    case Some{_}:
      True{}

# and so does one read after a comma
def get_or(-A: Data, got: Maybe<&2, A>, other: A) -> A:  # noqa: L001 only proofs read it
  match got:
    case None{}:
      other
    case Some{value}:
      value

# the same value was taken
def some_one(-A: Data, +one: A, +value: A, eq: {Some{one} == Some{value} : Maybe<&2, A>}) ->  # noqa: S003
  {value == one : A}:
  Equal.sym(A, one, value, Equal.cong(Maybe<&2, A>, A, m => get_or(A, m, one), Some{one}, Some{value}, eq))

# the items after a value, said of one equal to it
def after_same(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +value: S.Of(of),
  +one: S.Of(of),
  +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  e: {value == one : S.Of(of)},
  after: AfterSpec(tree, of, left0, at0, value <> acc, values, l, a)
) -> AfterSpec(tree, of, left0, at0, one <> acc, values, l, a):
  %e : AfterSpec(tree, of, left0, at0, _ <> acc, values, l, a)
  after

# the reader's way to another place with the same items before it, then on
def onward_after(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +vs: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +before: V.Json,
  +one: Parse.Slot,
  +two: Parse.Slot,
  first: {R.over(arr_at(before, one, more), R.view(tree, left0, at0))  # noqa: S003 a premise over one line
    == R.over(arr_at(before, two, more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  on: Onward(tree, of, l1, a1, vs, l, a, more, before, two)
) -> Onward(tree, of, left0, at0, vs, l, a, more, before, one):
  (+js, p) = on
  (all, rest) = p
  (js, (all, Equal.trans(Maybe<&2, V.Json>, R.over(arr_at(before, one, more), R.view(tree, left0, at0)),
    R.over(arr_at(before, two, more), R.view(tree, l1, a1)),
    R.over(arr_done(before, js, more), R.view(tree, l, a)), first, rest)))

# a comma was passed: the next item's start
def after_comma(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  stops: W.Stops(R.view(tree, left0, at0)),
  items: ItemsSpec(tree, of, l1, a1, acc, values, l, a),
  comma: @+more: List<&2, Parse.Frame> -> @+before: V.Json ->{R.over(arr_at(before, Parse.SComma{}, more),  # noqa: S003
    R.view(tree, left0, at0)) == R.over(arr_at(before, Parse.SValue{}, more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>}
) -> AfterSpec(tree, of, left0, at0, acc, values, l, a):
  (+vs, p) = items
  (same, on) = p
  (stops, (vs, (same, more => before => onward_after(tree, of, left0, at0, l1, a1, vs, l, a, more, before,
    Parse.SComma{}, Parse.SValue{}, comma(more, before), on(more, before)))))

# no comma: the same place, past the blanks
def after_blanks(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  back: W.Stops(R.view(tree, l1, a1)) -> W.Stops(R.view(tree, left0, at0)),
  after: AfterSpec(tree, of, l1, a1, acc, values, l, a),
  blanks: @+more: List<&2, Parse.Frame> -> @+before: V.Json ->{R.over(arr_at(before, Parse.SComma{},  # noqa: S003
    more),
    R.view(tree, left0, at0)) == R.over(arr_at(before, Parse.SComma{}, more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>}
) -> AfterSpec(tree, of, left0, at0, acc, values, l, a):
  (stops, p0) = after
  (+vs, p) = p0
  (same, on) = p
  (back(stops), (vs, (same, more => before => onward_after(tree, of, left0, at0, l1, a1, vs, l, a, more, before,
    Parse.SComma{}, Parse.SComma{}, blanks(more, before), on(more, before)))))

# the value the walk had when it looked for a comma
def after_claim(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  +value: S.Of(of),
  +acc: List<&2, S.Of(of)>,
  past: Walk.Past,
  _nil: R.Tokened(tree, left, at, Read.Start{}, [], 6, past),
  tokened: @+more: List<&2, Parse.Frame> -> @+before: V.Json ->  # noqa: S003 a premise over one line
    R.Tokened(tree, left, at, Read.Open{Parse.FArr{before, Parse.SComma{}}}, more, 6, past),
  stops: {M.passed_it(past) == True{} : Bool} -> W.Stops(R.view(tree, left, at)),
  back: Back(tree, left, at, past),
  out: Walk.Out<List<&2, S.Of(of)>>,
  done: Claim(tree, Walk.Comma{of, past, value <> acc}, out)
) -> Done(List<&2, S.Of(of)>, tree, out, v => l => a => AfterClaim(tree, of,
  Walk.Out{Walk.Cur{Held.held(tree), left, at}, Some{value}}, acc, v, l, a)):
  match past:
    case Walk.Past{Walk.Cur{words, +l1, +a1}, True{}}:
      done_map(List<&2, S.Of(of)>, tree, out,
        v => l => a => ItemsSpec(tree, of, l1, a1, value <> acc, v, l, a),
        v => l => a => AfterClaim(tree, of, Walk.Out{Walk.Cur{Held.held(tree), left, at}, Some{value}}, acc, v, l, a),
        v => l => a => items => (value, ({==}, after_comma(tree, of, left, at, l1, a1, value <> acc, v, l, a,
          stops({==}), items,
          more => before => token_eq(tree, left, at, words, l1, a1, arr_at(before, Parse.SComma{}, more),
            arr_at(before, Parse.SValue{}, more), tokened(more, before))))),
        done)
    case Walk.Past{Walk.Cur{words, +l1, +a1}, False{}}:
      done_map(List<&2, S.Of(of)>, tree, out,
        v => l => a => AfterSpec(tree, of, l1, a1, value <> acc, v, l, a),
        v => l => a => AfterClaim(tree, of, Walk.Out{Walk.Cur{Held.held(tree), left, at}, Some{value}}, acc, v, l, a),
        v => l => a => after => (value, ({==}, after_blanks(tree, of, left, at, l1, a1, value <> acc, v, l, a,
          back, after,
          more => before => token_eq(tree, left, at, words, l1, a1, arr_at(before, Parse.SComma{}, more),
            arr_at(before, Parse.SComma{}, more), tokened(more, before))))),
        done)

# a `]` after an item ends the list the reader has
def end_chain(
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +more: List<&2, Parse.Frame>,
  +before: V.Json,
  eq: {R.over(arr_at(before, Parse.SComma{}, more), R.view(tree, left0, at0))  # noqa: S003 a premise over one line
    == R.over(R.passed(2, Read.Open{Parse.FArr{before, Parse.SComma{}}}, more), R.view(tree, l1, a1)) : Maybe<&2,
    V.Json>}
) -> {R.over(arr_at(before, Parse.SComma{}, more), R.view(tree, left0, at0))
  == R.over(arr_done(before, [], more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>}:
  Equal.trans(Maybe<&2, V.Json>, R.over(arr_at(before, Parse.SComma{}, more), R.view(tree, left0, at0)),
    R.over(R.passed(2, Read.Open{Parse.FArr{before, Parse.SComma{}}}, more), R.view(tree, l1, a1)),
    R.over(arr_done(before, [], more), R.view(tree, l1, a1)), eq,
    Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, l1, a1)),
      R.passed(2, Read.Open{Parse.FArr{before, Parse.SComma{}}}, more), arr_done(before, [], more),
      closes_arr(before, more)))

# a list with no items is claimed from where it opened
def open_end(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32
) -> Claim(tree, Walk.Open{of, Walk.Arr{Walk.Cur{Held.held(tree), left, at}, True{}, True{}}},
  Walk.Out{Walk.Cur{Held.held(tree), left, at}, Some{[]}}):
  ({==}, ({==}, ({==}, ({==}, {==}))))

# and one with items from what is said of them
def open_items(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  out: Walk.Out<List<&2, S.Of(of)>>,
  done: Itemed(tree, of, left, at, [], out)
) -> Claim(tree, Walk.Open{of, Walk.Arr{Walk.Cur{Held.held(tree), left, at}, True{}, False{}}}, out):
  done_map(List<&2, S.Of(of)>, tree, out,
    v => l => a => ItemsSpec(tree, of, left, at, [], v, l, a),
    v => l => a => {True{} == True{} : Bool} & OpenSpec(tree, False{}, of, left, at, v, l, a),
    _v => _l => _a => items => ({==}, items), done)

# what the walk of a record's fields says of its result
def Fielded(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Of(shape)>
) -> Type:
  Done(S.Of(shape), tree, out, v => l => a => FieldsSpec(tree, shape, record, skips, first, left, at, v, l, a))

# the object the members make, closed, is the value there
def object_here(
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +ms: List<&2, Sh.Mem>
) -> {Read.put.closed(V.JObj{V.reverse(Sh.push(ms, V.JNil{}), V.JNil{})}, F.under(pl, more))
  == Read.put(V.JObj{Sh.chain(ms)}, F.top.of(pl), more) : Read.Read}:
  %Equal.sym(V.Json, V.reverse(Sh.push(ms, V.JNil{}), V.JNil{}), Sh.chain(ms), Sh.push_chain(ms)) :
    {Read.put.closed(V.JObj{_}, F.under(pl, more)) == Read.put(V.JObj{Sh.chain(ms)}, F.top.of(pl), more) : Read.Read}
  closed_here(pl, V.JObj{Sh.chain(ms)}, more)

# members the fields all name leave a closed record satisfied
def closed_record(
  shape: S.Shape,
  +ms: List<&2, Sh.Mem>,
  _record: Record(shape),
  only: {Walked.only(Sh.chain(ms), Declared.names(shape)) == True{} : Bool}
) -> {Walked.closed(shape, V.JObj{Sh.chain(ms)}) == True{} : Bool}:
  match shape:
    case S.Row{_, _, _, _, _}:
      only
    case S.End{}:
      only
    case S.Str{}:
      {==}
    case S.One{_}:
      {==}
    case S.Formed{_}:
      {==}
    case S.Whole{_, _}:
      {==}
    case S.Signed{_, _}:
      {==}
    case S.Dec{}:
      {==}
    case S.Flag{}:
      {==}
    case S.Many{_}:
      {==}
    case S.Opt{_}:
      {==}
    case S.Named{_, _}:
      {==}
    case S.Strict{_}:
      {==}
    case S.Dict{_}:
      {==}
    case S.Obj{}:
      {==}
    case S.Any{}:
      {==}

# a value that is no record has no member too many
def closed_other(
  shape: S.Shape,
  +json: V.Json,
  other: {Declared.is_record(shape) == False{} : Bool}
) -> {Walked.closed(shape, json) == True{} : Bool}:
  match shape:
    case S.Row{_, _, _, _, _}:
      Empty.absurd({Walked.closed(shape, json) == True{} : Bool}, Bools.impossible(
        Equal.sym(Bool, True{}, False{}, other)))
    case S.End{}:
      Empty.absurd({Walked.closed(S.End{}, json) == True{} : Bool}, Bools.impossible(
        Equal.sym(Bool, True{}, False{}, other)))
    case S.Str{}:
      {==}
    case S.One{_}:
      {==}
    case S.Formed{_}:
      {==}
    case S.Whole{_, _}:
      {==}
    case S.Signed{_, _}:
      {==}
    case S.Dec{}:
      {==}
    case S.Flag{}:
      {==}
    case S.Many{_}:
      {==}
    case S.Opt{_}:
      {==}
    case S.Named{_, _}:
      {==}
    case S.Strict{_}:
      {==}
    case S.Dict{_}:
      {==}
    case S.Obj{}:
      {==}
    case S.Any{}:
      {==}

# the reader over the item, and then over those after it
def item_chain(
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +json: V.Json,
  +js: List<&2, V.Json>,
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +before: V.Json,
  item: {R.over(arr_at(before, Parse.SValue{}, more), R.view(tree, left0, at0))  # noqa: S003 a premise over one line
    == R.over(arr_at(V.JCons{json, before}, Parse.SComma{}, more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  rest: {R.over(arr_at(V.JCons{json, before}, Parse.SComma{}, more), R.view(tree, l1, a1))
    == R.over(arr_done(V.JCons{json, before}, js, more), R.view(tree, l, a)) : Maybe<&2, V.Json>}
) -> {R.over(arr_at(before, Parse.SValue{}, more), R.view(tree, left0, at0))
  == R.over(arr_done(before, json <> js, more), R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  Equal.trans(Maybe<&2, V.Json>, R.over(arr_at(before, Parse.SValue{}, more), R.view(tree, left0, at0)),
    R.over(arr_at(V.JCons{json, before}, Parse.SComma{}, more), R.view(tree, l1, a1)),
    R.over(arr_done(before, json <> js, more), R.view(tree, l, a)), item, rest)

# an item before the others is read before them
def item_join(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(of),
  +vs: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +before: V.Json,
  +json: V.Json,
  reads: Sh.Reads(of, json, value),
  item: {R.over(arr_at(before, Parse.SValue{}, more), R.view(tree, left0, at0))  # noqa: S003 a premise over one line
    == R.over(arr_at(V.JCons{json, before}, Parse.SComma{}, more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  on: Onward(tree, of, l1, a1, vs, l, a, more, V.JCons{json, before}, Parse.SComma{})
) -> Onward(tree, of, left0, at0, value <> vs, l, a, more, before, Parse.SValue{}):
  (+js, p) = on
  (all, rest) = p
  (json <> js, (Sh.items_read(of, json, value, js, vs, reads, all),
    item_chain(tree, left0, at0, l1, a1, json, js, l, a, more, before, item, rest)))

# the reading over an item and then over the items after it
def item_onward(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(of),
  +vs: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +before: V.Json,
  stops: W.Stops(R.view(tree, l1, a1)),
  first: ValSpec(tree, F.Item{before}, more, of, left0, at0, value, l1, a1),
  on: @+b: V.Json -> Onward(tree, of, l1, a1, vs, l, a, more, b, Parse.SComma{})
) -> Onward(tree, of, left0, at0, value <> vs, l, a, more, before, Parse.SValue{}):
  (+json, p) = first
  (reads, p2) = p
  (_, chain) = p2
  item_join(tree, of, left0, at0, l1, a1, value, vs, l, a, more, before, json, reads, chain(stops),
    on(V.JCons{json, before}))

# an item, then what follows it
def item_spec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(of),
  +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  first: @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, of, left0, at0, value, l1, a1),
  after: AfterSpec(tree, of, l1, a1, value <> acc, values, l, a)
) -> ItemsSpec(tree, of, left0, at0, acc, values, l, a):
  (stops, q) = after
  (+vs, q2) = q
  (same, on) = q2
  (value <> vs, (Equal.trans(List<&2, S.Of(of)>, values,
      List.append(&2, S.Of(of), List.reverse(&2, S.Of(of), value <> acc), vs),
      List.append(&2, S.Of(of), List.reverse(&2, S.Of(of), acc), value <> vs), same,
      read_one(S.Of(of), value, acc, vs)),
    more => before => item_onward(tree, of, left0, at0, l1, a1, value, vs, l, a, more, before, stops,
      first(F.Item{before}, more), b => on(more, b))))

# the value after is the one before's
def items_next(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +acc: List<&2, S.Of(of)>,
  +values: List<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  got: Maybe<&2, S.Of(of)>,
  item: Got(S.Of(of), got, l1, a1, v => l => a => @+pl: F.Place -> @+more: List<&2,  # noqa: S003
    Parse.Frame> -> ValSpec(tree, pl, more, of, left0, at0, v, l, a)),
  next: &value: S.Of(of) -> {got == Some{value} : Maybe<&2, S.Of(of)>} &
    AfterSpec(tree, of, l1, a1, value <> acc, values, l, a)
) -> ItemsSpec(tree, of, left0, at0, acc, values, l, a):
  match got:
    case None{}:
      (+value, p) = next
      (no, _) = p
      Empty.absurd(ItemsSpec(tree, of, left0, at0, acc, values, l, a), Bools.impossible(
        Equal.cong(Maybe<&2, S.Of(of)>, Bool, m => is_some(S.Of(of), m), None{}, Some{value}, no)))
    case Some{+one}:
      (+value, p) = next
      (eq, after) = p
      item_spec(tree, of, left0, at0, l1, a1, one, acc, values, l, a, item,
        after_same(tree, of, l1, a1, value, one, acc, values, l, a, some_one(S.Of(of), one, value, eq), after))

# the value an item's walk took, and the items after it
def items_claim(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +acc: List<&2, S.Of(of)>,
  before: Walk.Out<S.Of(of)>,
  item: Done(S.Of(of), tree, before, v => l => a => @+pl: F.Place -> @+more: List<&2,  # noqa: S003
    Parse.Frame> -> ValSpec(tree, pl, more, of, left0, at0, v, l, a)),
  out: Walk.Out<List<&2, S.Of(of)>>,
  after: Claim(tree, Walk.After{of, before, acc}, out)
) -> Itemed(tree, of, left0, at0, acc, out):
  match before:
    case Walk.Out{Walk.Cur{words, +l1, +a1}, got}:
      (_, spec) = item
      done_map(List<&2, S.Of(of)>, tree, out,
        v => l => a => AfterClaim(tree, of, Walk.Out{Walk.Cur{words, l1, a1}, got}, acc, v, l, a),
        v => l => a => ItemsSpec(tree, of, left0, at0, acc, v, l, a),
        v => l => a => next => items_next(tree, of, left0, at0, l1, a1, acc, v, l, a, got, spec, next), after)

# no more items: the `]`
def end_claim(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  +acc: List<&2, S.Of(of)>,
  past: Walk.Past,
  nil: R.Tokened(tree, left, at, Read.Start{}, [], 2, past),
  tokened: @+more: List<&2, Parse.Frame> -> @+before: V.Json ->  # noqa: S003 a premise over one line
    R.Tokened(tree, left, at, Read.Open{Parse.FArr{before, Parse.SComma{}}}, more, 2, past),
  stops: {M.passed_it(past) == True{} : Bool} -> W.Stops(R.view(tree, left, at))
) -> Aftered(tree, of, left, at, acc, Walk.items.end(S.Of(of), past, acc)):
  match past:
    case Walk.Past{Walk.Cur{words, +l1, +a1}, False{}}:
      (words_of_token(tree, left, at, words, l1, a1, Read.idle(Read.Start{}, []), Read.idle(Read.Start{}, []), nil),
        Unit{})
    case Walk.Past{Walk.Cur{words, +l1, +a1}, True{}}:
      (words_of_token(tree, left, at, words, l1, a1, Read.idle(Read.Start{}, []),
          R.passed(2, Read.Start{}, []), nil),
        (stops({==}), ([], (Equal.sym(List<&2, S.Of(of)>,
            List.append(&2, S.Of(of), List.reverse(&2, S.Of(of), acc), []), List.reverse(&2, S.Of(of), acc),
            app_nil(S.Of(of), List.reverse(&2, S.Of(of), acc))),
          more => before => ([], (Sh.turns_nil(of, of),
            end_chain(tree, left, at, l1, a1, more, before,
              token_eq(tree, left, at, words, l1, a1, arr_at(before, Parse.SComma{}, more),
                R.passed(2, Read.Open{Parse.FArr{before, Parse.SComma{}}}, more), tokened(more, before)))))))))

# --- records ---

# what a record from its `{` says at one place
def Recorded(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +shape: S.Shape,
  +skips: Bool,
  +left0: Nat,
  +at0: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32
) -> Type:
  &ms: List<&2, Sh.Mem> ->
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), Declared.names(shape)) == True{} : Bool}) &
    Sh.Reads(shape, V.JObj{Sh.chain(ms)}, value) &
    {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
      == R.over(Read.put(V.JObj{Sh.chain(ms)}, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}

# the `{`, the members and the `}`
def record_chain(
  +tree: Held.Tree,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +l: Nat,
  +a: U32,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +ms: List<&2, Sh.Mem>,
  opened: {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))  # noqa: S003 a premise over one line
    == R.over(R.passed(3, F.top.of(pl), more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  members: {R.over(M.between_members(True{}, V.JNil{}, F.under(pl, more)), R.view(tree, l1, a1))
    == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, V.JNil{}), V.JNil{})}, F.under(pl, more)),
    R.view(tree, l, a)) : Maybe<&2, V.Json>}
) -> {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))
  == R.over(Read.put(V.JObj{Sh.chain(ms)}, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)),
    R.over(M.between_members(True{}, V.JNil{}, F.under(pl, more)), R.view(tree, l1, a1)),
    R.over(Read.put(V.JObj{Sh.chain(ms)}, F.top.of(pl), more), R.view(tree, l, a)),
    Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0)),
      R.over(R.passed(3, F.top.of(pl), more), R.view(tree, l1, a1)),
      R.over(M.between_members(True{}, V.JNil{}, F.under(pl, more)), R.view(tree, l1, a1)), opened,
      Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, l1, a1)),
        R.passed(3, F.top.of(pl), more), M.between_members(True{}, V.JNil{}, F.under(pl, more)),
        opens_obj(pl, more))),
    Equal.trans(Maybe<&2, V.Json>,
      R.over(M.between_members(True{}, V.JNil{}, F.under(pl, more)), R.view(tree, l1, a1)),
      R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, V.JNil{}), V.JNil{})}, F.under(pl, more)),
        R.view(tree, l, a)),
      R.over(Read.put(V.JObj{Sh.chain(ms)}, F.top.of(pl), more), R.view(tree, l, a)), members,
      Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, l, a)),
        Read.put.closed(V.JObj{V.reverse(Sh.push(ms, V.JNil{}), V.JNil{})}, F.under(pl, more)),
        Read.put(V.JObj{Sh.chain(ms)}, F.top.of(pl), more), object_here(pl, more, ms))))

# the reading of an object is the record's, once its members are read
def record_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +shape: S.Shape,
  +skips: Bool,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  opened: {R.over(Read.idle(F.top.of(pl), more), R.view(tree, left0, at0))  # noqa: S003 a premise over one line
    == R.over(R.passed(3, F.top.of(pl), more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  members: Membered(tree, shape, shape, skips, True{}, l1, a1, value, l, a, F.under(pl, more), V.JNil{})
) -> Recorded(tree, pl, more, shape, skips, left0, at0, value, l, a):
  (+ms, p) = members
  (_, p2) = p
  (closed, p3) = p2
  (reads, chain) = p3
  (ms, (closed, (reads, record_chain(tree, left0, at0, l1, a1, l, a, pl, more, ms, opened, chain))))

# a record from its `{`, by whether there was one
def record_past(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +left0: Nat,
  +at0: U32,
  +l1: Nat,
  +a1: U32,
  +ok: Bool,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  -words: Array<U32>,
  spec: {ok == True{} : Bool} & FieldsSpec(tree, shape, shape, skips, True{}, l1, a1, value, l, a),
  tokened: @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->  # noqa: S003 a premise over one line
    R.Tokened(tree, left0, at0, F.top.of(pl), more, 3, Walk.Past{Walk.Cur{words, l1, a1}, ok})
) -> @+pl: F.Place -> @+more: List<&2, Parse.Frame> ->
  Recorded(tree, pl, more, shape, skips, left0, at0, value, l, a):
  match ok:
    case False{}:
      (no, _) = spec
      pl => more => Empty.absurd(Recorded(tree, pl, more, shape, skips, left0, at0, value, l, a), Bools.impossible(no))
    case True{}:
      (_, fields) = spec
      (_, members) = fields
      pl => more => record_at(tree, pl, more, shape, skips, left0, at0, l1, a1, value, l, a,
        token_eq(tree, left0, at0, words, l1, a1, Read.idle(F.top.of(pl), more), R.passed(3, F.top.of(pl), more),
          tokened(pl, more)),
        members(F.under(pl, more), V.JNil{}))

# the walk's record, from its `{` to the reading of its value
def record_done(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +left0: Nat,
  +at0: U32,
  past: Walk.Past,
  tokened: @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> R.Tokened(tree, left0, at0, F.top.of(pl), more, 3, past),
  out: Walk.Out<S.Of(shape)>,
  done: Claim(tree, Walk.Record{shape, past, skips}, out),
  -end: S.Of(shape) -> Nat -> U32 -> Type,
  each: @+v: S.Of(shape) -> @+l: Nat -> @+a: U32 -> @got: (@+pl: F.Place -> @+more: List<&2,  # noqa: S003
    Parse.Frame> -> Recorded(tree, pl, more, shape, skips, left0, at0, v, l, a)) -> end(v, l, a)
) -> Done(S.Of(shape), tree, out, end):
  match past:
    case Walk.Past{Walk.Cur{words, +l1, +a1}, +ok}:
      done_map(S.Of(shape), tree, out,
        v => l => a => {ok == True{} : Bool} & FieldsSpec(tree, shape, shape, skips, True{}, l1, a1, v, l, a),
        end,
        v => l => a => spec => each(v, l, a,
          record_past(tree, shape, skips, left0, at0, l1, a1, ok, v, l, a, words, spec, tokened)),
        done)

# a record as a value
def recorded_val(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +shape: S.Shape,
  +left: Nat,
  +at: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  got: Recorded(tree, pl, more, shape, True{}, left, at, value, l, a)
) -> ValSpec(tree, pl, more, shape, left, at, value, l, a):
  (+ms, p) = got
  (_, p2) = p
  (reads, chain) = p2
  (V.JObj{Sh.chain(ms)}, (reads, (Unit{}, _stops => chain)))

# a record that stands where a value does
def record_val(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Of(shape)>,
  done: Claim(tree, Walk.Record{shape, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), True{}}, out)
) -> Done(S.Of(shape), tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, shape, left, at, v, l, a)):
  record_done(tree, shape, True{}, left, at, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3),
    pl => more => R.token_ok(tree, left, at, F.top.of(pl), more, 3, {==}), out, done,
    v => l => a => @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, shape, left, at, v, l, a),
    v => l => a => got => pl => more => recorded_val(tree, pl, more, shape, left, at, v, l, a, got(pl, more)))

# a record with no member skipped, as a strict record's value
def recorded_strict(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  +proper: {Declared.proper(of) == True{} : Bool},
  +value: S.Of(of),
  +l: Nat,
  +a: U32,
  got: Recorded(tree, pl, more, of, False{}, left, at, value, l, a)
) -> ValSpec(tree, pl, more, S.Strict{of}, left, at, value, l, a):
  (+ms, p) = got
  (closed, p2) = p
  (reads, chain) = p2
  (V.JObj{Sh.chain(ms)}, (Strict.reads_strict(of, V.JObj{Sh.chain(ms)}, value, proper,
    Strict.only_known(ms, Declared.names(of), Declared.names(of), Sh.within_self(Declared.names(of)),
      closed({==})), reads), (Unit{}, _stops => chain)))

# a strict record that stands where a value does
def strict_val(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  +proper: {Declared.proper(of) == True{} : Bool},
  out: Walk.Out<S.Of(of)>,
  done: Claim(tree, Walk.Record{of, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), False{}}, out)
) -> Done(S.Of(of), tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,
  Parse.Frame> -> ValSpec(tree, pl, more, S.Strict{of}, left, at, v, l, a)):
  record_done(tree, of, False{}, left, at, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3),
    pl => more => R.token_ok(tree, left, at, F.top.of(pl), more, 3, {==}), out, done,
    v => l => a => @+pl: F.Place -> @+more: List<&2, Parse.Frame>
      -> ValSpec(tree, pl, more, S.Strict{of}, left, at, v, l, a),
    v => l => a => got => pl => more => recorded_strict(tree, pl, more, of, left, at, proper, v, l, a, got(pl, more)))

# a record that is the whole text's value
def recorded_top(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +left: Nat,
  +at: U32,
  record: Record(shape),
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  got: Recorded(tree, F.Rooted{}, [], shape, False{}, left, at, value, l, a)
) -> TopSpec(tree, shape, left, at, value, l, a):
  (+ms, p) = got
  (closed, p2) = p
  (reads, chain) = p2
  (V.JObj{Sh.chain(ms)}, (reads, (closed_record(shape, ms, record, closed({==})), _stops => chain)))

# a record that is the whole document
def record_top(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +left: Nat,
  +at: U32,
  record: Record(shape),
  out: Walk.Out<S.Of(shape)>,
  done: Claim(tree, Walk.Record{shape, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), False{}}, out)
) -> Done(S.Of(shape), tree, out, v => l => a => TopSpec(tree, shape, left, at, v, l, a)):
  record_done(tree, shape, False{}, left, at, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3),
    pl => more => R.token_ok(tree, left, at, F.top.of(pl), more, 3, {==}), out, done,
    v => l => a => TopSpec(tree, shape, left, at, v, l, a),
    v => l => a => got => recorded_top(tree, shape, left, at, record, v, l, a, got(F.Rooted{}, [])))

# a value that is no record, as the whole text's value
def top_spec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +left: Nat,
  +at: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  other: {Declared.is_record(shape) == False{} : Bool},
  spec: ValSpec(tree, F.Rooted{}, [], shape, left, at, value, l, a)
) -> TopSpec(tree, shape, left, at, value, l, a):
  (+json, p) = spec
  (reads, p2) = p
  (_, chain) = p2
  (json, (reads, (closed_other(shape, json, other), chain)))

# a document that is one value of another shape
def top_val(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +left: Nat,
  +at: U32,
  +other: {Declared.is_record(shape) == False{} : Bool},
  out: Walk.Out<S.Of(shape)>,
  done: Done(S.Of(shape), tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,  # noqa: S003
    Parse.Frame> -> ValSpec(tree, pl, more, shape, left, at, v, l, a))
) -> Done(S.Of(shape), tree, out, v => l => a => TopSpec(tree, shape, left, at, v, l, a)):
  done_map(S.Of(shape), tree, out,
    v => l => a => @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, shape, left, at, v, l, a),
    v => l => a => TopSpec(tree, shape, left, at, v, l, a),
    v => l => a => spec => top_spec(tree, shape, left, at, v, l, a, other, spec(F.Rooted{}, [])), done)

# --- a record's end ---

# past a member or in a new object, the reader is idle with the object open
def between_is(
  first: Bool,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>
) -> {M.between_members(first, pairs, more) == Read.idle(M.obj_top(first, pairs), more) : Read.Read}:
  match first:
    case True{}:
      {==}
    case False{}:
      {==}

# the same reading from a place before: its members are read from there
def membered_back(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left0: Nat,
  +at0: U32,
  +left1: Nat,
  +at1: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  step: {R.over(M.between_members(first, pairs, more), R.view(tree, left0, at0))  # noqa: S003 a premise over one line
    == R.over(M.between_members(first, pairs, more), R.view(tree, left1, at1)) : Maybe<&2, V.Json>},
  members: Membered(tree, shape, record, skips, first, left1, at1, value, l, a, more, pairs)
) -> Membered(tree, shape, record, skips, first, left0, at0, value, l, a, more, pairs):
  (+ms, p) = members
  (keys, p2) = p
  (closed, p3) = p2
  (turns, chain) = p3
  (ms, (keys, (closed, (turns, Equal.trans(Maybe<&2, V.Json>,
    R.over(M.between_members(first, pairs, more), R.view(tree, left0, at0)),
    R.over(M.between_members(first, pairs, more), R.view(tree, left1, at1)),
    R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(first, pairs)), V.JNil{})}, more), R.view(tree, l, a)),
    step, chain)))))

# no member is left, and the `}` stands here
def end_members(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  closes: {R.over(Read.idle(M.obj_top(first, pairs), more), R.view(tree, left, at))  # noqa: S003
    == R.over(R.passed(4, M.obj_top(first, pairs), more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>}
) -> Membered(tree, S.End{}, record, skips, first, left, at, Unit{}, l1, a1, more, pairs):
  +done = Read.put.closed(V.JObj{V.reverse(M.base(first, pairs), V.JNil{})}, more)
  ([], ({==}, (_e => {==}, (vs => Sh.reads_end([], record, skips, {==}, vs),
    Equal.trans(Maybe<&2, V.Json>, R.over(M.between_members(first, pairs, more), R.view(tree, left, at)),
      R.over(Read.idle(M.obj_top(first, pairs), more), R.view(tree, left, at)), R.over(done, R.view(tree, l1, a1)),
      Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, left, at)),
        M.between_members(first, pairs, more), Read.idle(M.obj_top(first, pairs), more),
          between_is(first, pairs, more)),
      Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(M.obj_top(first, pairs), more), R.view(tree, left, at)),
        R.over(R.passed(4, M.obj_top(first, pairs), more), R.view(tree, l1, a1)), R.over(done, R.view(tree, l1, a1)),
        closes,
        Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, l1, a1)),
          R.passed(4, M.obj_top(first, pairs), more), done, closes_obj(first, pairs, more))))))))

# no field is left and the `}` is passed: the members end here
def end_fields(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +value: Unit,
  +l: Nat,
  +a: U32,
  there: {l == l1 : Nat} & {a == a1 : U32},
  later: {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  closes: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->{R.over(Read.idle(M.obj_top(first, pairs),  # noqa: S003
    more),
    R.view(tree, left, at)) == R.over(R.passed(4, M.obj_top(first, pairs), more), R.view(tree, l1, a1)) : Maybe<&2,
    V.Json>}
) -> FieldsSpec(tree, S.End{}, record, skips, first, left, at, value, l, a):
  match value:
    case Unit{}:
      (el, ea) = there
      %Equal.sym(Nat, l, l1, el) : FieldsSpec(tree, S.End{}, record, skips, first, left, at, Unit{}, _, a)
      %Equal.sym(U32, a, a1, ea) : FieldsSpec(tree, S.End{}, record, skips, first, left, at, Unit{}, l1, _)
      (later, more => pairs => end_members(tree, record, skips, first, left, at, l1, a1, more, pairs,
        closes(more, pairs)))

# two places that read a text alike read the members alike
def between_same(
  +tree: Held.Tree,
  +first: Bool,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  same: {R.over(Read.idle(M.obj_top(first, pairs), more), R.view(tree, left, at))  # noqa: S003 a premise over one line
    == R.over(Read.idle(M.obj_top(first, pairs), more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>}
) -> {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))
  == R.over(M.between_members(first, pairs, more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>}:
  %Equal.sym(Read.Read, M.between_members(first, pairs, more), Read.idle(M.obj_top(first, pairs), more),
      between_is(first, pairs, more)) :
    {R.over(_, R.view(tree, left, at)) == R.over(_, R.view(tree, l1, a1)) : Maybe<&2, V.Json>}
  same

# fields read from past the blanks are read from before them
def fields_back(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  back: W.Stops(R.view(tree, l1, a1)) -> W.Stops(R.view(tree, left, at)),
  spec: FieldsSpec(tree, shape, record, skips, first, l1, a1, value, l, a),
  blanks: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->{R.over(Read.idle(M.obj_top(first, pairs),  # noqa: S003
    more),
    R.view(tree, left, at)) == R.over(Read.idle(M.obj_top(first, pairs), more), R.view(tree, l1, a1)) : Maybe<&2,
    V.Json>}
) -> FieldsSpec(tree, shape, record, skips, first, left, at, value, l, a):
  (later, members) = spec
  (e => back(later(e)), more => pairs => membered_back(tree, shape, record, skips, first, left, at, l1, a1, value, l, a,
    more, pairs, between_same(tree, first, pairs, more, left, at, l1, a1, blanks(more, pairs)),
    members(more, pairs)))

# the end of a record's fields, by whether a `}` was passed
def fields_end(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  past: Walk.Past,
  _nil: R.Tokened(tree, left, at, Read.Start{}, [], 4, past),
  tokened: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->  # noqa: S003 a premise over one line
    R.Tokened(tree, left, at, M.obj_top(first, pairs), more, 4, past),
  stops: {M.passed_it(past) == True{} : Bool} -> W.Stops(R.view(tree, left, at)),
  back: Back(tree, left, at, past),
  out: Walk.Out<Unit>,
  done: Claim(tree, Walk.Shut{record, skips, first, past}, out)
) -> Fielded(tree, S.End{}, record, skips, first, left, at, out):
  match past:
    case Walk.Past{Walk.Cur{words, +l1, +a1}, True{}}:
      done_map(Unit, tree, out,
        _v => l => a => {l == l1 : Nat} & {a == a1 : U32},
        v => l => a => FieldsSpec(tree, S.End{}, record, skips, first, left, at, v, l, a),
        v => l => a => there => end_fields(tree, record, skips, first, left, at, l1, a1, v, l, a, there,
          _e => stops({==}),
          more => pairs => token_eq(tree, left, at, words, l1, a1, Read.idle(M.obj_top(first, pairs), more),
            R.passed(4, M.obj_top(first, pairs), more), tokened(more, pairs))),
        done)
    case Walk.Past{Walk.Cur{words, +l1, +a1}, False{}}:
      done_map(Unit, tree, out,
        v => l => a => FieldsSpec(tree, S.End{}, record, skips, first, l1, a1, v, l, a),
        v => l => a => FieldsSpec(tree, S.End{}, record, skips, first, left, at, v, l, a),
        v => l => a => spec => fields_back(tree, S.End{}, record, skips, first, left, at, l1, a1, v, l, a, back, spec,
          more => pairs => token_eq(tree, left, at, words, l1, a1, Read.idle(M.obj_top(first, pairs), more),
            Read.idle(M.obj_top(first, pairs), more), tokened(more, pairs))),
        done)

# --- a member that no field names ---

# nothing is skipped where nothing may be
def went_skips(
  skips: Bool,
  +record: S.Shape,
  +first: Bool,
  +left: Nat,
  +at: U32,
  -words: Array<U32>,
  went: {M.went(Walk.skip.member(skips, record, first, Walk.Cur{words, left, at})) == True{} : Bool}
) -> {skips == True{} : Bool}:
  match skips:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(went))

# whether a member was skipped, seen from where it started
def Skip(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +record: S.Shape,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  got: Walk.Skipped
) -> Type:
  M.Skipped(tree, left, at, Declared.names(record), M.between_members(first, pairs, more), M.base(first, pairs), more,
    got)

# SkippedDone
def SkippedDone(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  skipped: Walk.Skipped,
  out: Walk.Out<S.Of(shape)>
) -> Type:
  match skipped:
    case Walk.Skipped{Walk.Cur{_, +l1, +a1}, +ok}:
      Done(S.Of(shape), tree, out, v => l => a =>
        FieldsSpec(tree, shape, record, skips, next_first(ok, first), l1, a1, v, l, a))

# a member the walk skipped, as the reader took it
def took_of(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +names: List<&2, String>,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  got: M.Skipped(tree, left, at, names, rd0, pairs, more, Walk.Skipped{Walk.Cur{words, l, a}, True{}})
) -> M.Took(tree, left, at, names, rd0, pairs, more, l, a, True{}):
  (_, took) = got
  took

# the members after a skipped one, with it in front
def skipped_member(  # noqa: L001,S009,S010 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +lt: Nat,
  +ax: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  +yes: {skips == True{} : Bool},
  record_is: Record(shape),
  proper: Proper(shape),
  within: Within(shape, record),
  +key: String,
  +val: V.Json,
  +unknown: {Declared.has(key, Declared.names(record)) == False{} : Bool},
  step: {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))  # noqa: S003 a premise over one line
    == R.over(M.between_members(False{}, V.JPair{key, val, M.base(first, pairs)}, more),
    R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  members: Membered(tree, shape, record, skips, False{}, l1, a1, value, lt, ax, more,
    V.JPair{key, val, M.base(first, pairs)})
) -> Membered(tree, shape, record, skips, first, left, at, value, lt, ax, more, pairs):
  (+ms, p) = members
  (keys, p2) = p
  (_, p3) = p2
  (turns, chain) = p3
  +has = {Declared.has(key, Declared.names(shape)) : Bool}
  +extra = {Bool.and(skips, Bool.not(Declared.has(key, Declared.names(record)))) : Bool}
  +passes = {%Equal.sym(Bool, skips, True{}, yes) :
      {Bool.and(_, Bool.not(Declared.has(key, Declared.names(record)))) == True{} : Bool}
    %Equal.sym(Bool, Declared.has(key, Declared.names(record)), False{}, unknown) :
      {Bool.and(True{}, Bool.not(_)) == True{} : Bool}
    {==}
    : {Bool.and(skips, Bool.not(Declared.has(key, Declared.names(record)))) == True{} : Bool}}
  (Sh.Mem{key, val} <> ms, (Bools.both(Bool.or(has, extra),
      Sh.keys(ms, Declared.names(shape), Declared.names(record), skips), Bools.or_right(has, extra, passes), keys),
    (e => Empty.absurd({Walked.only(Sh.chain(Sh.Mem{key, val} <> ms), Declared.names(shape)) == True{} : Bool},
        Bools.impossible(Equal.trans(Bool, False{}, skips, True{}, Equal.sym(Bool, skips, False{}, e), yes))),
      (vs => Equal.trans(Maybe<&2, List<&2, S.Of(shape)>>,
          Quick.read.turns(shape, V.JObj{Sh.chain(Sh.Mem{key, val} <> ms)} <> vs, record),
          Quick.read.turns(shape, V.JObj{Sh.chain(ms)} <> vs, record),
          Quick.cons(S.Of(shape), Some{value}, Quick.read.turns(shape, vs, record)),
          Sh.passed_by(shape, key, val, ms, record, vs, record_is, proper, within, unknown), turns(vs)),
        Equal.trans(Maybe<&2, V.Json>, R.over(M.between_members(first, pairs, more), R.view(tree, left, at)),
          R.over(M.between_members(False{}, V.JPair{key, val, M.base(first, pairs)}, more), R.view(tree, l1, a1)),
          R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(Sh.Mem{key, val} <> ms, M.base(first, pairs)), V.JNil{})},
            more), R.view(tree, lt, ax)), step, chain)))))

# the same, once that member is known
def skipped_one(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  +yes: {skips == True{} : Bool},
  record_is: Record(shape),
  proper: Proper(shape),
  within: Within(shape, record),
  took: M.Took(tree, left, at, Declared.names(record), M.between_members(first, pairs, more),  # noqa: S003
    M.base(first, pairs),
    more, l1, a1, True{}),
  inner: @+b: V.Json -> Membered(tree, shape, record, skips, False{}, l1, a1, value, l, a, more, b)
) -> Membered(tree, shape, record, skips, first, left, at, value, l, a, more, pairs):
  (+key, p) = took
  (+val, p2) = p
  (unknown, step) = p2
  skipped_member(tree, shape, record, skips, first, left, at, l1, a1, value, l, a, more, pairs, yes, record_is,
    proper, within, key, val, unknown, step, inner(V.JPair{key, val, M.base(first, pairs)}))

# the fields read, by whether the skip went on
def skipped_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +lt: Nat,
  +ax: U32,
  +ok: Bool,
  -words: Array<U32>,
  spec: FieldsSpec(tree, shape, record, skips, next_first(ok, first), l1, a1, value, lt, ax),
  nil: Skip(tree, record, first, left, at, [], V.JNil{}, Walk.Skipped{Walk.Cur{words, l1, a1}, ok}),
  took: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->  # noqa: S003 a premise over one line
    Skip(tree, record, first, left, at, more, pairs, Walk.Skipped{Walk.Cur{words, l1, a1}, ok}),
  stops: {ok == True{} : Bool} -> {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  may: {ok == True{} : Bool} -> {skips == True{} : Bool},
  record_is: Record(shape),
  proper: Proper(shape),
  within: Within(shape, record)
) -> FieldsSpec(tree, shape, record, skips, first, left, at, value, lt, ax):
  match ok:
    case False{}:
      (_, p) = nil
      (el, ea) = p
      %el : FieldsSpec(tree, shape, record, skips, first, _, at, value, lt, ax)
      %ea : FieldsSpec(tree, shape, record, skips, first, l1, _, value, lt, ax)
      spec
    case True{}:
      (_, members) = spec
      (e => stops({==}, e), more => pairs => skipped_one(tree, shape, record, skips, first, left, at, l1, a1, value,
        lt, ax, more, pairs, may({==}), record_is, proper, within,
        took_of(tree, left, at, Declared.names(record), M.between_members(first, pairs, more), M.base(first, pairs),
          more, words, l1, a1, took(more, pairs)),
        b => members(more, b)))

# fields after a member that was, or wasn't, skipped are fields from before it
def skipped_fields(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  skipped: Walk.Skipped,
  nil: Skip(tree, record, first, left, at, [], V.JNil{}, skipped),
  took: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json -> Skip(tree, record, first, left, at, more, pairs, skipped),
  stops: {M.went(skipped) == True{} : Bool} -> {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  may: {M.went(skipped) == True{} : Bool} -> {skips == True{} : Bool},
  record_is: Record(shape),
  proper: Proper(shape),
  within: Within(shape, record),
  out: Walk.Out<S.Of(shape)>,
  done: SkippedDone(tree, shape, record, skips, first, skipped, out)
) -> Fielded(tree, shape, record, skips, first, left, at, out):
  match skipped:
    case Walk.Skipped{Walk.Cur{words, +l1, +a1}, +ok}:
      done_map(S.Of(shape), tree, out,
        v => l => a => FieldsSpec(tree, shape, record, skips, next_first(ok, first), l1, a1, v, l, a),
        v => l => a => FieldsSpec(tree, shape, record, skips, first, left, at, v, l, a),
        v => l => a => spec => skipped_at(tree, shape, record, skips, first, left, at, l1, a1, v, l, a, ok, words, spec,
          nil, took, stops, may, record_is, proper, within),
        done)

# --- a field whose name is met ---

# a field and those after it, read
def Pairs(+presence: S.Presence, +of: S.Shape, +rest: S.Shape) -> Data:  # noqa: L001 only proofs read it
  Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>

# the next member is met by the field's name: the fields from before it
def met_members(  # noqa: L001,S009,S010 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +hyp: S.Held(presence, S.Of(of)),
  +after: S.Of(rest),
  +lt: Nat,
  +ax: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  step: {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))  # noqa: S003 a premise over one line
    == R.over(M.value_state(M.base(first, pairs), name, more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  valued: Valued(tree, name, presence, of, rest, record, skips, l1, a1, hyp, after, lt, ax, more, M.base(first, pairs))
) -> Membered(tree, S.Row{name, says, presence, of, rest}, record, skips, first, left, at, (hyp, after), lt, ax, more,
  pairs):
  (+json, p) = valued
  (+ms, p2) = p
  (keys, p3) = p2
  (closed, p4) = p3
  (holds, p5) = p4
  (others, chain) = p5
  +all = {Declared.names(rest) : List<&2, String>}
  +named = {name <> all : List<&2, String>}
  +extra = {Bool.and(skips, Bool.not(Declared.has(name, Declared.names(record)))) : Bool}
  +mine = {Bools.or_left(String.eq(name, name), Declared.has(name, all), Text.text_same(name))
    : {Declared.has(name, named) == True{} : Bool}}
  (Sh.Mem{name, json} <> ms, (Bools.both(Bool.or(Declared.has(name, named), extra),
      Sh.keys(ms, named, Declared.names(record), skips), Bools.or_left(Declared.has(name, named), extra, mine),
      Sh.keys_more(ms, name, all, Declared.names(record), skips, keys)),
    (e => Bools.both(Declared.has(name, named), Walked.only(Sh.chain(ms), Walked.without(name, named)), mine,
        %Equal.sym(Bool, String.eq(name, name), True{}, Text.text_same(name)) :
          {Walked.only(Sh.chain(ms), Bool.pick(List<&2, String>, _, all, name <> Walked.without(name, all)))
            == True{} : Bool}
        closed(e)),
      (vs => Sh.reads_row(name, says, presence, of, rest, record, Some{json}, Sh.chain(Sh.Mem{name, json} <> ms),
          V.JObj{Sh.chain(ms)}, hyp, after, Sh.turn_next(name, json, Sh.chain(ms)), holds, others, vs),
        Equal.trans(Maybe<&2, V.Json>, R.over(M.between_members(first, pairs, more), R.view(tree, left, at)),
          R.over(M.value_state(M.base(first, pairs), name, more), R.view(tree, l1, a1)),
          R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(Sh.Mem{name, json} <> ms, M.base(first, pairs)), V.JNil{})},
            more), R.view(tree, lt, ax)), step, chain)))))

# a member that has the field's name, given to that field
def met_fields(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  value: Pairs(presence, of, rest),
  +l: Nat,
  +a: U32,
  stops: {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  step: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->{R.over(M.between_members(first, pairs, more),  # noqa: S003
    R.view(tree, left, at)) == R.over(M.value_state(M.base(first, pairs), name, more), R.view(tree, l1, a1)) : Maybe<&2,
    V.Json>},
  spec: MetSpec(tree, name, presence, of, rest, record, skips, l1, a1, value, l, a)
) -> FieldsSpec(tree, S.Row{name, says, presence, of, rest}, record, skips, first, left, at, value, l, a):
  match value:
    case Tuple{+h, +after}:
      (stops, more => pairs => met_members(tree, name, says, presence, of, rest, record, skips, first, left, at, l1,
        a1, h, after, l, a, more, pairs, step(more, pairs), spec(more, M.base(first, pairs))))

# a try that met the name had the comma a later member needs
def try_stops(  # noqa: L001 only proofs read it
  first: Bool,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +name: String,
  met: {M.met(Walk.try.member(first, name, Walk.Cur{Held.held(tree), left, at})) == True{} : Bool},
  later: {first == False{} : Bool}
) -> W.Stops(R.view(tree, left, at)):
  match first:
    case True{}:
      Empty.absurd(W.Stops(R.view(tree, left, at)), Bools.impossible(Equal.sym(Bool, True{}, False{}, later)))
    case False{}:
      M.token_stops(tree, left, at, 6, {==},
        M.try_comma(Walk.token(Walk.Cur{Held.held(tree), left, at}, 6), name, left, at, met))

# where trying a field's name at a member leaves the reading
def Trying(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  got: Walk.Try
) -> Type:
  M.Tried(tree, left, at, name, M.between_members(first, pairs, more), M.base(first, pairs), more, got)

# a name that was met leaves the reading where its value stands
def tried_step(
  +tree: Held.Tree,
  +name: String,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  got: Trying(tree, name, first, left, at, more, pairs, Walk.Try{Walk.Cur{words, l, a}, True{}})
) -> {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))
  == R.over(M.value_state(M.base(first, pairs), name, more), R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  (_, met) = got
  met

# what a try's claim is, by whether the name was met
def TryDone(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  try: Walk.Try,
  out: Walk.Out<Pairs(presence, of, rest)>
) -> Type:
  match try:
    case Walk.Try{Walk.Cur{_, +l1, +a1}, +hit}:
      Done(Pairs(presence, of, rest), tree, out, v => l => a =>
        TriedSpec(tree, hit, name, says, presence, of, rest, record, skips, first, l1, a1, v, l, a))

# the fields read, by whether the name was the field's
def tried_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +hit: Bool,
  -words: Array<U32>,
  value: Pairs(presence, of, rest),
  +l: Nat,
  +a: U32,
  nil: Trying(tree, name, first, left, at, [], V.JNil{}, Walk.Try{Walk.Cur{words, l1, a1}, hit}),
  tried: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->  # noqa: S003 a premise over one line
    Trying(tree, name, first, left, at, more, pairs, Walk.Try{Walk.Cur{words, l1, a1}, hit}),
  stops: {hit == True{} : Bool} -> {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  spec: TriedSpec(tree, hit, name, says, presence, of, rest, record, skips, first, l1, a1, value, l, a)
) -> FieldsSpec(tree, S.Row{name, says, presence, of, rest}, record, skips, first, left, at, value, l, a):
  match hit:
    case False{}:
      (_, p) = nil
      (el, ea) = p
      %el : FieldsSpec(tree, S.Row{name, says, presence, of, rest}, record, skips, first, _, at, value, l, a)
      %ea : FieldsSpec(tree, S.Row{name, says, presence, of, rest}, record, skips, first, l1, _, value, l, a)
      spec
    case True{}:
      met_fields(tree, name, says, presence, of, rest, record, skips, first, left, at, l1, a1, value, l, a,
        e => stops({==}, e),
        more => pairs => tried_step(tree, name, first, left, at, more, pairs, words, l1, a1, tried(more, pairs)),
        spec)

# a row of fields, from what the try of its name says
def fields_row(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  try: Walk.Try,
  nil: Trying(tree, name, first, left, at, [], V.JNil{}, try),
  tried: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json -> Trying(tree, name, first, left, at, more, pairs, try),
  stops: {M.met(try) == True{} : Bool} -> {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  out: Walk.Out<Pairs(presence, of, rest)>,
  done: TryDone(tree, name, says, presence, of, rest, record, skips, first, try, out)
) -> Fielded(tree, S.Row{name, says, presence, of, rest}, record, skips, first, left, at, out):
  match try:
    case Walk.Try{Walk.Cur{words, +l1, +a1}, +hit}:
      done_map(Pairs(presence, of, rest), tree, out,
        v => l => a => TriedSpec(tree, hit, name, says, presence, of, rest, record, skips, first, l1, a1, v, l, a),
        v => l => a => FieldsSpec(tree, S.Row{name, says, presence, of, rest}, record, skips, first, left, at, v, l, a),
        v => l => a => spec => tried_at(tree, name, says, presence, of, rest, record, skips, first, left, at, l1, a1,
          hit, words, v, l, a, nil, tried, stops, spec),
        done)

# --- the value of a met field ---

# what the walk of a field's value says, as that field takes it
def Slots(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +presence: S.Presence,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  out: Walk.Out<S.Held(presence, S.Of(of))>
) -> Type:
  Done(S.Held(presence, S.Of(of)), tree, out, x => l => a =>
    @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->
      Slot(tree, name, presence, of, left0, at0, x, l, a, more, pairs))

# the one value of a list of one is what was read
def only_one(
  -A: Data,
  got: Maybe<&2, A>
) -> {Quick.first(A, Quick.cons(A, got, Some{[]})) == got : Maybe<&2, A>}:
  match got:
    case None{}:
      {==}
    case Some{_}:
      {==}

# a needed field takes the value read as it is
def slot_needed(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +x: S.Of(of),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  spec: ValSpec(tree, F.Member{pairs, name}, more, of, left0, at0, x, l, a)
) -> Slot(tree, name, S.Needed{}, of, left0, at0, x, l, a, more, pairs):
  (+json, p) = spec
  (reads, p2) = p
  (_, chain) = p2
  (json, (Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, S.Of(of)>, g => Quick.first(S.Of(of), g),
    Quick.read.turns(of, [json], of), Some{[x]}, Sh.reads_alone(of, json, x, reads)), chain))

# so does a field with a default whose member is there
def slot_or(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +value: V.Json,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +x: S.Of(of),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  spec: ValSpec(tree, F.Member{pairs, name}, more, of, left0, at0, x, l, a)
) -> Slot(tree, name, S.Or{value}, of, left0, at0, x, l, a, more, pairs):
  (+json, p) = spec
  (reads, p2) = p
  (_, chain) = p2
  (json, (Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, S.Of(of)>, g => Quick.first(S.Of(of), g),
    Quick.read.turns(of, [json], of), Some{[x]}, Sh.reads_alone(of, json, x, reads)), chain))

# and a field that may be left out, whose member is there
def slot_omittable(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +x: S.Of(of),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  spec: ValSpec(tree, F.Member{pairs, name}, more, of, left0, at0, x, l, a)
) -> Slot(tree, name, S.Omittable{}, of, left0, at0, Some{x}, l, a, more, pairs):
  (+json, p) = spec
  (reads, p2) = p
  (_, chain) = p2
  (json, (Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, Maybe<&2, S.Of(of)>>, g => Quick.perhaps(S.Of(of), g),
    Quick.read.turns(of, [json], of), Some{[x]}, Sh.reads_alone(of, json, x, reads)), chain))

# where there is no none, what was read is kept as it is
def kept(
  +of: S.Shape,
  x: Maybe<&2, S.Of(of)>,
  none: {S.unsent(of) == None{} : Maybe<&2, S.Of(of)>}
) -> {cleared(of, x) == x : Maybe<&2, S.Of(of)>}:
  match x:
    case None{}:
      none
    case Some{_}:
      {==}

# nothing is read of a null that is taken as missing
def unsent_read(
  +of: S.Shape,
  +json: V.Json,
  null_is: {Check.is_null(json) == True{} : Bool}
) -> {Quick.perhaps(S.Of(of), Quick.read.turns(of, Quick.unless.null(json), of)) == Some{None{}} : Maybe<&2, Maybe<&2,
  S.Of(of)>>}:
  %Equal.sym(Bool, Check.is_null(json), True{}, null_is) :
    {Quick.perhaps(S.Of(of), Quick.read.turns(of, Bool.pick(List<&2, V.Json>, _, Nil{}, [json]), of))
      == Some{None{}} : Maybe<&2, Maybe<&2, S.Of(of)>>}
  %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, [], of), Some{[]}, Sh.turns_nil(of, of)) :
    {Quick.perhaps(S.Of(of), _) == Some{None{}} : Maybe<&2, Maybe<&2, S.Of(of)>>}
  {==}

# what is no null is read as it stands
def sent_read(
  +of: S.Shape,
  +json: V.Json,
  +x: Maybe<&2, S.Of(of)>,
  null_is: {Check.is_null(json) == False{} : Bool},
  reads: {Quick.perhaps(S.Of(of), Quick.read.turns(of, Quick.unless.null(json), of)) == Some{x} :
    Maybe<&2, Maybe<&2,
    S.Of(of)>>}
) -> {Quick.perhaps(S.Of(of), Quick.read.turns(of, [json], of)) == Some{x} : Maybe<&2, Maybe<&2, S.Of(of)>>}:
  Equal.trans(Maybe<&2, Maybe<&2, S.Of(of)>>, Quick.perhaps(S.Of(of), Quick.read.turns(of, [json], of)),
    Quick.perhaps(S.Of(of), Quick.read.turns(of, Quick.unless.null(json), of)), Some{x},
    Equal.cong(Bool, Maybe<&2, Maybe<&2, S.Of(of)>>,
      b => Quick.perhaps(S.Of(of), Quick.read.turns(of, Bool.pick(List<&2, V.Json>, b, Nil{}, [json]), of)),
      False{}, Check.is_null(json), Equal.sym(Bool, Check.is_null(json), False{}, null_is)),
    reads)

# the only JSON that is null
def only_null(
  json: V.Json,
  null_is: {Check.is_null(json) == True{} : Bool}
) -> {json == V.JNull{} : V.Json}:
  match json:
    case V.JNull{}:
      {==}
    case V.JBool{a}:
      Empty.absurd({V.JBool{a} == V.JNull{} : V.Json}, Bools.impossible(null_is))
    case V.JNum{a}:
      Empty.absurd({V.JNum{a} == V.JNull{} : V.Json}, Bools.impossible(null_is))
    case V.JStr{a}:
      Empty.absurd({V.JStr{a} == V.JNull{} : V.Json}, Bools.impossible(null_is))
    case V.JArr{a}:
      Empty.absurd({V.JArr{a} == V.JNull{} : V.Json}, Bools.impossible(null_is))
    case V.JObj{a}:
      Empty.absurd({V.JObj{a} == V.JNull{} : V.Json}, Bools.impossible(null_is))
    case V.JNil{}:
      Empty.absurd({V.JNil{} == V.JNull{} : V.Json}, Bools.impossible(null_is))
    case V.JCons{a, b}:
      Empty.absurd({V.JCons{a, b} == V.JNull{} : V.Json}, Bools.impossible(null_is))
    case V.JPair{a, b, c}:
      Empty.absurd({V.JPair{a, b, c} == V.JNull{} : V.Json}, Bools.impossible(null_is))
    case V.JSpan{a, b}:
      Empty.absurd({V.JSpan{a, b} == V.JNull{} : V.Json}, Bools.impossible(null_is))
    case V.JBind{a, b, c, d}:
      Empty.absurd({V.JBind{a, b, c, d} == V.JNull{} : V.Json}, Bools.impossible(null_is))

# one of two, taken off
def flat(-A: Data, got: Maybe<&2, Maybe<&2, A>>) -> Maybe<&2, A>:  # noqa: L001 only proofs read it
  match got:
    case None{}:
      None{}
    case Some{value}:
      value

# what is some none is none
def held_none(
  -A: Data,
  x: Maybe<&2, A>,
  none: {Some{None{}} == Some{x} : Maybe<&2, Maybe<&2, A>>}
) -> {None{} == x : Maybe<&2, A>}:
  Equal.cong(Maybe<&2, Maybe<&2, A>>, Maybe<&2, A>, m => flat(A, m), Some{None{}}, Some{x}, none)

# the same, with the none there is
def cleared_found(
  +of: S.Shape,
  +json: V.Json,
  +x: Maybe<&2, S.Of(of)>,
  is_json: {json == V.JNull{} : V.Json},
  none: {Some{None{}} == Some{x} : Maybe<&2, Maybe<&2, S.Of(of)>>},
  found: &u: S.Of(of) -> {S.unsent(of) == Some{u} : Maybe<&2, S.Of(of)>} &  # noqa: S003 a premise over one line
    {Quick.read.turns(of, [V.JNull{}], of) == Some{[u]} : Maybe<&2, List<&2, S.Of(of)>>}
) -> {Quick.perhaps(S.Of(of), Quick.read.turns(of, [json], of)) == Some{cleared(of, x)} : Maybe<&2, Maybe<&2,
  S.Of(of)>>}:
  (+u, p) = found
  (unsent, reads) = p
  %Equal.sym(V.Json, json, V.JNull{}, is_json) :
    {Quick.perhaps(S.Of(of), Quick.read.turns(of, [_], of)) == Some{cleared(of, x)}
      : Maybe<&2, Maybe<&2, S.Of(of)>>}
  %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, [V.JNull{}], of), Some{[u]}, reads) :
    {Quick.perhaps(S.Of(of), _) == Some{cleared(of, x)} : Maybe<&2, Maybe<&2, S.Of(of)>>}
  %held_none(S.Of(of), x, none) : {Some{Some{u}} == Some{cleared(of, _)} : Maybe<&2, Maybe<&2, S.Of(of)>>}
  %Equal.sym(Maybe<&2, S.Of(of)>, S.unsent(of), Some{u}, unsent) : {Some{Some{u}} == Some{_} : Maybe<&2, Maybe<&2,
    S.Of(of)>>}
  {==}

# a null read by a shape that may be null, when it is sent as a value
def cleared_at(
  +of: S.Shape,
  +json: V.Json,
  +x: Maybe<&2, S.Of(of)>,
  is_json: {json == V.JNull{} : V.Json},
  okay: {S.nullable(of) == True{} : Bool},
  none: {Some{None{}} == Some{x} : Maybe<&2, Maybe<&2, S.Of(of)>>}
) -> {Quick.perhaps(S.Of(of), Quick.read.turns(of, [json], of)) == Some{cleared(of, x)} : Maybe<&2, Maybe<&2,
  S.Of(of)>>}:
  cleared_found(of, json, x, is_json, none, Sh.null_reads(of, okay))

# by the shapes that may be null
def never_none(
  of: S.Shape,
  +json: V.Json,
  okay: {S.nullable(of) == True{} : Bool},
  reads: {Quick.perhaps(S.Of(of), Quick.read.turns(of, [json], of)) == Some{None{}} : Maybe<&2, Maybe<&2, S.Of(of)>>}
) -> {True{} == False{} : Bool}:
  match of:
    case S.Opt{+y}:
      Sh.read_one(Maybe<&2, S.Of(y)>, Quick.perhaps(S.Of(y), Quick.read.turns(y, Quick.unless.null(json), y)),
        Equal.trans(Maybe<&2, Maybe<&2, Maybe<&2, S.Of(y)>>>,
          Quick.perhaps(Maybe<&2, S.Of(y)>, Quick.cons(Maybe<&2, S.Of(y)>,
            Quick.perhaps(S.Of(y), Quick.read.turns(y, Quick.unless.null(json), y)), Some{[]})),
          Quick.perhaps(S.Of(S.Opt{y}), Quick.read.turns(S.Opt{y}, [json], S.Opt{y})), Some{None{}},
          Equal.cong(Maybe<&2, List<&2, Maybe<&2, S.Of(y)>>>, Maybe<&2, Maybe<&2, Maybe<&2, S.Of(y)>>>,
            t => Quick.perhaps(Maybe<&2, S.Of(y)>, Quick.cons(Maybe<&2, S.Of(y)>,
              Quick.perhaps(S.Of(y), Quick.read.turns(y, Quick.unless.null(json), y)), t)),
            Some{[]}, Quick.read.turns(S.Opt{y}, [], S.Opt{y}),
            Equal.sym(Maybe<&2, List<&2, Maybe<&2, S.Of(y)>>>, Quick.read.turns(S.Opt{y}, [], S.Opt{y}), Some{[]},
              Sh.turns_nil(S.Opt{y}, S.Opt{y}))),
          reads))
    case S.Named{+name, +y}:
      Sh.read_one(S.Of(y), Quick.first(S.Of(y), Quick.read.turns(y, [json], y)),
        Equal.trans(Maybe<&2, Maybe<&2, S.Of(y)>>,
          Quick.perhaps(S.Of(y), Quick.cons(S.Of(y), Quick.first(S.Of(y), Quick.read.turns(y, [json], y)), Some{[]})),
          Quick.perhaps(S.Of(S.Named{name, y}), Quick.read.turns(S.Named{name, y}, [json], S.Named{name, y})),
          Some{None{}},
          Equal.cong(Maybe<&2, List<&2, S.Of(y)>>, Maybe<&2, Maybe<&2, S.Of(y)>>,
            t => Quick.perhaps(S.Of(y), Quick.cons(S.Of(y), Quick.first(S.Of(y), Quick.read.turns(y, [json], y)), t)),
            Some{[]}, Quick.read.turns(S.Named{name, y}, [], S.Named{name, y}),
            Equal.sym(Maybe<&2, List<&2, S.Of(y)>>, Quick.read.turns(S.Named{name, y}, [], S.Named{name, y}), Some{[]},
              Sh.turns_nil(S.Named{name, y}, S.Named{name, y}))),
          reads))
    case S.Strict{y}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.Dict{y}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.Str{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.One{a}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.Formed{form}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.Whole{a, b}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.Signed{a, b}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.Dec{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.Flag{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.Many{a}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.Obj{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.Any{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.End{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))
    case S.Row{a, b, c, d, e}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(okay))

# what is read of one value by a shape that may be null is never none
def full(
  +of: S.Shape,
  +json: V.Json,
  x: Maybe<&2, S.Of(of)>,
  okay: {S.nullable(of) == True{} : Bool},
  reads: {Quick.perhaps(S.Of(of), Quick.read.turns(of, [json], of)) == Some{x} : Maybe<&2, Maybe<&2, S.Of(of)>>}
) -> {cleared(of, x) == x : Maybe<&2, S.Of(of)>}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      Empty.absurd({S.unsent(of) == None{} : Maybe<&2, S.Of(of)>},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, never_none(of, json, okay, reads))))

# the same for a shape that may be null, by whether a null was sent
def cleared_null(
  null: Bool,
  +of: S.Shape,
  +json: V.Json,
  +x: Maybe<&2, S.Of(of)>,
  okay: {S.nullable(of) == True{} : Bool},
  +null_is: {Check.is_null(json) == null : Bool},
  +reads: {Quick.perhaps(S.Of(of), Quick.read.turns(of, Quick.unless.null(json), of)) == Some{x} :
    Maybe<&2, Maybe<&2,
    S.Of(of)>>}
) -> {Quick.perhaps(S.Of(of), Quick.read.turns(of, [json], of)) == Some{cleared(of, x)} : Maybe<&2, Maybe<&2,
  S.Of(of)>>}:
  match null:
    case True{}:
      cleared_at(of, json, x, only_null(json, null_is), okay,
        Equal.trans(Maybe<&2, Maybe<&2, S.Of(of)>>, Some{None{}},
          Quick.perhaps(S.Of(of), Quick.read.turns(of, Quick.unless.null(json), of)), Some{x},
          Equal.sym(Maybe<&2, Maybe<&2, S.Of(of)>>,
            Quick.perhaps(S.Of(of), Quick.read.turns(of, Quick.unless.null(json), of)), Some{None{}},
            unsent_read(of, json, null_is)),
          reads))
    case False{}:
      %Equal.sym(Maybe<&2, S.Of(of)>, cleared(of, x), x, full(of, json, x, okay,
          sent_read(of, json, x, null_is, reads))) :
        {Quick.perhaps(S.Of(of), Quick.read.turns(of, [json], of)) == Some{_} : Maybe<&2, Maybe<&2, S.Of(of)>>}
      sent_read(of, json, x, null_is, reads)

# whether what was read in an optional field is what the walk keeps of it
def cleared_read(
  nullable: Bool,
  +of: S.Shape,
  +json: V.Json,
  +x: Maybe<&2, S.Of(of)>,
  okay: {S.nullable(of) == nullable : Bool},
  reads: {Quick.perhaps(S.Of(of), Quick.read.turns(of, Quick.unless.null(json), of)) == Some{x} :
    Maybe<&2, Maybe<&2,
    S.Of(of)>>}
) -> {Quick.perhaps(S.Of(of), Quick.read.turns(of, Quick.given( Bool.pick(S.Presence, nullable, S.Needed{},
  S.Optional{}), Some{json}), of)) == Some{cleared(of, x)} : Maybe<&2, Maybe<&2, S.Of(of)>>}:
  match nullable:
    case False{}:
      %Equal.sym(Maybe<&2, S.Of(of)>, cleared(of, x), x, kept(of, x, Sh.never_unsent(of, okay))) :
        {Quick.perhaps(S.Of(of), Quick.read.turns(of, Quick.unless.null(json), of)) == Some{_}
          : Maybe<&2, Maybe<&2, S.Of(of)>>}
      reads
    case True{}:
      cleared_null(Check.is_null(json), of, json, x, okay, {==}, reads)

# a field that may be missing takes `null` as missing
def slot_optional(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +x: Maybe<&2, S.Of(of)>,
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  spec: ValSpec(tree, F.Member{pairs, name}, more, S.Opt{of}, left0, at0, x, l, a)
) -> Slot(tree, name, S.Optional{}, of, left0, at0, cleared(of, x), l, a, more, pairs):
  (+json, p) = spec
  (reads, p2) = p
  (_, chain) = p2
  +read = {Quick.perhaps(S.Of(of), Quick.read.turns(of, Quick.unless.null(json), of))
    : Maybe<&2, Maybe<&2, S.Of(of)>>}
  (json, (cleared_read(S.nullable(of), of, json, x, {==}, Equal.trans(Maybe<&2, Maybe<&2, S.Of(of)>>, read,
    Quick.first(Maybe<&2, S.Of(of)>, Quick.cons(Maybe<&2, S.Of(of)>, read, Some{[]})), Some{x},
    Equal.sym(Maybe<&2, Maybe<&2, S.Of(of)>>,
      Quick.first(Maybe<&2, S.Of(of)>, Quick.cons(Maybe<&2, S.Of(of)>, read, Some{[]})), read,
      only_one(Maybe<&2, S.Of(of)>, read)),
    Equal.cong(Maybe<&2, List<&2, Maybe<&2, S.Of(of)>>>, Maybe<&2, Maybe<&2, S.Of(of)>>,
      g => Quick.first(Maybe<&2, S.Of(of)>, g), Quick.read.turns(S.Opt{of}, [json], S.Opt{of}), Some{[x]},
      Sh.reads_alone(S.Opt{of}, json, x, reads)))), chain))

# the walk's result for a needed field
def slots_needed(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  out: Walk.Out<S.Of(of)>,
  done: Done(S.Of(of), tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,  # noqa: S003 a premise over one line
    Parse.Frame> -> ValSpec(tree, pl, more, of, left0, at0, v, l, a))
) -> Slots(tree, name, S.Needed{}, of, left0, at0, out):
  done_map(S.Of(of), tree, out,
    v => l => a => @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, of, left0, at0, v, l, a),
    v => l => a => @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->
      Slot(tree, name, S.Needed{}, of, left0, at0, v, l, a, more, pairs),
    v => l => a => spec => more => pairs => slot_needed(tree, name, of, left0, at0, v, l, a, more, pairs,
      spec(F.Member{pairs, name}, more)),
    done)

# the walk's result for a field with a default
def slots_or(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +value: V.Json,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  out: Walk.Out<S.Of(of)>,
  done: Done(S.Of(of), tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,  # noqa: S003 a premise over one line
    Parse.Frame> -> ValSpec(tree, pl, more, of, left0, at0, v, l, a))
) -> Slots(tree, name, S.Or{value}, of, left0, at0, out):
  done_map(S.Of(of), tree, out,
    v => l => a => @+pl: F.Place -> @+more: List<&2, Parse.Frame> -> ValSpec(tree, pl, more, of, left0, at0, v, l, a),
    v => l => a => @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->
      Slot(tree, name, S.Or{value}, of, left0, at0, v, l, a, more, pairs),
    v => l => a => spec => more => pairs => slot_or(tree, name, value, of, left0, at0, v, l, a, more, pairs,
      spec(F.Member{pairs, name}, more)),
    done)

# the walk's result for a field that may be missing
def slots_optional(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  out: Walk.Out<Maybe<&2, S.Of(of)>>,
  done: Done(Maybe<&2, S.Of(of)>, tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,  # noqa: S003
    Parse.Frame> -> ValSpec(tree, pl, more, S.Opt{of}, left0, at0, v, l, a))
) -> Slots(tree, name, S.Optional{}, of, left0, at0, cleared.out(of, out)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      done
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+v}}:
      (same, spec) = done
      (same, more => pairs => slot_optional(tree, name, of, left0, at0, v, l, a, more, pairs,
        spec(F.Member{pairs, name}, more)))

# a value kept as one that may be missing leaves the words as they were
def just_done(  # noqa: L001 only proofs read it
  -A: Data,
  +tree: Held.Tree,
  out: Walk.Out<A>,
  -spec: A -> Nat -> U32 -> Type,
  done: Done(A, tree, out, spec)
) -> Done(Maybe<&2, A>, tree, Walk.just(A, out), _x => _l => _a => Unit):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      done
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+v}}:
      (same, _) = done
      (same, Unit{})

# the walk's result for a field that may be left out
def slots_omittable(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  out: Walk.Out<S.Of(of)>,
  done: Done(S.Of(of), tree, out, v => l => a => @+pl: F.Place -> @+more: List<&2,  # noqa: S003 a premise over one line
    Parse.Frame> -> ValSpec(tree, pl, more, of, left0, at0, v, l, a))
) -> Slots(tree, name, S.Omittable{}, of, left0, at0, Walk.just(S.Of(of), out)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      done
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+v}}:
      (same, spec) = done
      (same, more => pairs => slot_omittable(tree, name, of, left0, at0, v, l, a, more, pairs,
        spec(F.Member{pairs, name}, more)))

# a field's member before the members read for the fields after it
def present_rest(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +left0: Nat,
  +at0: U32,
  +l2: Nat,
  +a2: U32,
  +x: S.Held(presence, S.Of(of)),
  +after: S.Of(rest),
  +lt: Nat,
  +ax: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  +json: V.Json,
  holds: {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of),  # noqa: S003
    Some{json}), of))
    == Some{x} : Maybe<&2, S.Held(presence, S.Of(of))>},
  step: {R.over(M.value_state(pairs, name, more), R.view(tree, left0, at0))
    == R.over(M.between_members(False{}, V.JPair{name, json, pairs}, more), R.view(tree, l2, a2)) : Maybe<&2, V.Json>},
  members: Membered(tree, rest, record, skips, False{}, l2, a2, after, lt, ax, more, V.JPair{name, json, pairs})
) -> Valued(tree, name, presence, of, rest, record, skips, left0, at0, x, after, lt, ax, more, pairs):
  (+ms, p) = members
  (keys, p2) = p
  (closed, p3) = p2
  (turns, chain) = p3
  (json, (ms, (keys, (closed, (holds, (Equal.trans(Maybe<&2, List<&2, S.Of(rest)>>,
      Quick.read.turns(rest, [V.JObj{Sh.chain(ms)}], record),
      Quick.cons(S.Of(rest), Some{after}, Quick.read.turns(rest, [], record)), Some{[after]}, turns([]),
      Equal.cong(Maybe<&2, List<&2, S.Of(rest)>>, Maybe<&2, List<&2, S.Of(rest)>>,
        g => Quick.cons(S.Of(rest), Some{after}, g), Quick.read.turns(rest, [], record), Some{[]},
        Sh.turns_nil(rest, record))),
    Equal.trans(Maybe<&2, V.Json>, R.over(M.value_state(pairs, name, more), R.view(tree, left0, at0)),
      R.over(M.between_members(False{}, V.JPair{name, json, pairs}, more), R.view(tree, l2, a2)),
      R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, V.JPair{name, json, pairs}), V.JNil{})}, more),
        R.view(tree, lt, ax)), step, chain)))))))

# the value, then the fields after it
def present_value(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +left0: Nat,
  +at0: U32,
  +l2: Nat,
  +a2: U32,
  +x: S.Held(presence, S.Of(of)),
  +after: S.Of(rest),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  slot: Slot(tree, name, presence, of, left0, at0, x, l2, a2, more, pairs),
  stops: W.Stops(R.view(tree, l2, a2)),
  inner: @+b: V.Json -> Membered(tree, rest, record, skips, False{}, l2, a2, after, l, a, more, b)
) -> Valued(tree, name, presence, of, rest, record, skips, left0, at0, x, after, l, a, more, pairs):
  (+json, p) = slot
  (holds, chain) = p
  present_rest(tree, name, presence, of, rest, record, skips, left0, at0, l2, a2, x, after, l, a, more, pairs, json,
    holds, chain(stops), inner(V.JPair{name, json, pairs}))

# what a slot says of a value, it says of an equal one
def slot_same(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +presence: S.Presence,
  +of: S.Shape,
  +left0: Nat,
  +at0: U32,
  +x: S.Held(presence, S.Of(of)),
  +h: S.Held(presence, S.Of(of)),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  e: {h == x : S.Held(presence, S.Of(of))},
  slot: Slot(tree, name, presence, of, left0, at0, x, l, a, more, pairs)
) -> Slot(tree, name, presence, of, left0, at0, h, l, a, more, pairs):
  %Equal.sym(S.Held(presence, S.Of(of)), h, x, e) : Slot(tree, name, presence, of, left0, at0, _, l, a, more, pairs)
  slot

# a member that was there, in front of the record's others
def present_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +left0: Nat,
  +at0: U32,
  +l2: Nat,
  +a2: U32,
  got: Maybe<&2, S.Held(presence, S.Of(of))>,
  value: Pairs(presence, of, rest),
  +l: Nat,
  +a: U32,
  item: Got(S.Held(presence, S.Of(of)), got, l2, a2, x => l => a => @+more: List<&2,  # noqa: S003
    Parse.Frame> -> @+pairs: V.Json -> Slot(tree, name, presence, of, left0, at0, x, l, a, more, pairs)),
  spec: ThenSpec(tree, S.Held(presence, S.Of(of)), rest, record, skips, False{}, l2, a2, got, value, l, a)
) -> MetSpec(tree, name, presence, of, rest, record, skips, left0, at0, value, l, a):
  match got value:
    case None{} Tuple{h, _}:
      (no, _) = spec
      Empty.absurd(MetSpec(tree, name, presence, of, rest, record, skips, left0, at0, value, l, a),
        Bools.impossible(Equal.cong(Maybe<&2, S.Held(presence, S.Of(of))>, Bool,
          m => is_some(S.Held(presence, S.Of(of)), m), None{}, Some{h}, no)))
    case Some{+x} Tuple{+h, +after}:
      (eq, fields) = spec
      (later, members) = fields
      more => pairs => present_value(tree, name, presence, of, rest, record, skips, left0, at0, l2, a2, h, after, l, a,
        more, pairs,
        slot_same(tree, name, presence, of, left0, at0, x, h, l2, a2, more, pairs,
          some_one(S.Held(presence, S.Of(of)), x, h, eq), item(more, pairs)),
        later({==}), b => members(more, b))

# a met field: its value, and the fields after it
def present_claim(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +left0: Nat,
  +at0: U32,
  before: Walk.Out<S.Held(presence, S.Of(of))>,
  item: Slots(tree, name, presence, of, left0, at0, before),
  out: Walk.Out<Pairs(presence, of, rest)>,
  done: Claim(tree, Walk.Then{presence, of, rest, record, skips, False{}, before}, out)
) -> Done(Pairs(presence, of, rest), tree, out, v => l => a => MetSpec(tree, name, presence, of, rest, record, skips,
  left0, at0, v, l, a)):
  match before:
    case Walk.Out{Walk.Cur{words, +l2, +a2}, got}:
      (_, slot) = item
      done_map(Pairs(presence, of, rest), tree, out,
        v => l => a => ThenSpec(tree, S.Held(presence, S.Of(of)), rest, record, skips, False{}, l2, a2, got, v, l, a),
        v => l => a => MetSpec(tree, name, presence, of, rest, record, skips, left0, at0, v, l, a),
        v => l => a => spec => present_at(tree, name, presence, of, rest, record, skips, left0, at0, l2, a2, got, v, l,
          a, slot, spec),
        done)

# --- a value that is already known, then the fields after it ---

# a field's value goes in front of the values of the fields after it
def then_pair(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  -A: Data,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +x: A,
  out: Walk.Out<S.Of(rest)>,
  done: Fielded(tree, rest, record, skips, first, left, at, out)
) -> Done(Sigma<&2, &2, A, _ => S.Of(rest)>, tree, Walk.pair(A, S.Of(rest), x, out),
  v => l => a => ThenSpec(tree, A, rest, record, skips, first, left, at, Some{x}, v, l, a)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      (same, _) = done
      (same, Unit{})
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+after}}:
      (same, spec) = done
      (same, ({==}, spec))

# --- a field with no member ---

# the field's stand-in is what the walk took, then the fields after it
def absent_members(  # noqa: L001,S009,S010 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +hyp: S.Held(presence, S.Of(of)),
  +after: S.Of(rest),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  proper: Proper(S.Row{name, says, presence, of, rest}),
  within: Within(S.Row{name, says, presence, of, rest}, record),
  holds: {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), None{}),  # noqa: S003
    of))
    == Some{hyp} : Maybe<&2, S.Held(presence, S.Of(of))>},
  members: Membered(tree, rest, record, skips, first, left, at, after, l, a, more, pairs)
) -> Membered(tree, S.Row{name, says, presence, of, rest}, record, skips, first, left, at, (hyp, after), l, a, more,
  pairs):
  (+ms, p) = members
  (+keys, p2) = p
  (closed, p3) = p2
  (turns, chain) = p3
  +all = {Declared.names(rest) : List<&2, String>}
  +later = {Sh.later_free(name, of, rest, proper) : {Declared.has(name, all) == False{} : Bool}}
  +among = {Bools.left(Declared.has(name, Declared.names(record)), Sh.within(all, Declared.names(record)), within)
    : {Declared.has(name, Declared.names(record)) == True{} : Bool}}
  +free = {Sh.free_of(ms, name, all, Declared.names(record), skips, keys, later, among)
    : {Sh.free(ms, name) == True{} : Bool}}
  (ms, (Sh.keys_more(ms, name, all, Declared.names(record), skips, keys),
    (e => Sh.only_mono(Sh.chain(ms), name, all, later, closed(e)),
      (vs => Sh.reads_row(name, says, presence, of, rest, record, None{}, Sh.chain(ms), V.JObj{Sh.chain(ms)}, hyp,
        after,
          Sh.turn_free(ms, name, free), holds,
          Equal.trans(Maybe<&2, List<&2, S.Of(rest)>>, Quick.read.turns(rest, [V.JObj{Sh.chain(ms)}], record),
            Quick.cons(S.Of(rest), Some{after}, Quick.read.turns(rest, [], record)), Some{[after]}, turns([]),
            Equal.cong(Maybe<&2, List<&2, S.Of(rest)>>, Maybe<&2, List<&2, S.Of(rest)>>,
              g => Quick.cons(S.Of(rest), Some{after}, g), Quick.read.turns(rest, [], record), Some{[]},
              Sh.turns_nil(rest, record))), vs),
        chain))))

# a field with no member: its value is what stands for none
def absent_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +got: Maybe<&2, S.Held(presence, S.Of(of))>,
  value: Pairs(presence, of, rest),
  +l: Nat,
  +a: U32,
  proper: Proper(S.Row{name, says, presence, of, rest}),
  within: Within(S.Row{name, says, presence, of, rest}, record),
  holds: {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), None{}),  # noqa: S003
    of))
    == got : Maybe<&2,  S.Held(presence, S.Of(of))>},
  spec: ThenSpec(tree, S.Held(presence, S.Of(of)), rest, record, skips, first, left, at, got, value, l, a)
) -> FieldsSpec(tree, S.Row{name, says, presence, of, rest}, record, skips, first, left, at, value, l, a):
  match value:
    case Tuple{+h, +after}:
      (eq, fields) = spec
      (later, members) = fields
      (later, more => pairs => absent_members(tree, name, says, presence, of, rest, record, skips, first, left, at, h,
        after, l, a, more, pairs, proper, within,
        Equal.trans(Maybe<&2, S.Held(presence, S.Of(of))>,
          Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), None{}), of)), got,
            Some{h}, holds,
          eq),
        members(more, pairs)))

# the walk's own stand-in for a field with no member
def absent_claim(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +got: Maybe<&2, S.Held(presence, S.Of(of))>,
  proper: Proper(S.Row{name, says, presence, of, rest}),
  within: Within(S.Row{name, says, presence, of, rest}, record),
  holds: {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), None{}),  # noqa: S003
    of))
    == got : Maybe<&2,  S.Held(presence, S.Of(of))>},
  out: Walk.Out<Pairs(presence, of, rest)>,
  done: Claim(tree, Walk.Then{presence, of, rest, record, skips, first,
    Walk.Out{Walk.Cur{Held.held(tree), left, at}, got}}, out)
) -> Fielded(tree, S.Row{name, says, presence, of, rest}, record, skips, first, left, at, out):
  done_map(Pairs(presence, of, rest), tree, out,
    v => l => a => ThenSpec(tree, S.Held(presence, S.Of(of)), rest, record, skips, first, left, at, got, v, l, a),
    v => l => a => FieldsSpec(tree, S.Row{name, says, presence, of, rest}, record, skips, first, left, at, v, l, a),
    v => l => a => spec => absent_at(tree, name, says, presence, of, rest, record, skips, first, left, at, got, v, l, a,
      proper, within, holds, spec),
    done)

# so does one that may be left out
def omittable_holds(
  +of: S.Shape
) -> {Quick.held(S.Omittable{}, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(S.Omittable{}, of), None{}), of))
  == Some{None{}} : Maybe<&2, Maybe<&2, S.Of(of)>>}:
  %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, [], of), Some{[]}, Sh.turns_nil(of, of)) :
    {Quick.perhaps(S.Of(of), _) == Some{None{}} : Maybe<&2, Maybe<&2, S.Of(of)>>}
  {==}

# a field that may be missing holds no value when it is
def optional_holds(
  +of: S.Shape
) -> {Quick.held(S.Optional{}, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(S.Optional{}, of), None{}), of))
  == Some{None{}} : Maybe<&2, Maybe<&2, S.Of(of)>>}:
  %Equal.sym(List<&2, V.Json>, Quick.given(S.sent(S.Optional{}, of), None{}), [], Sh.nil_given(S.nullable(of))) :
    {Quick.perhaps(S.Of(of), Quick.read.turns(of, _, of)) == Some{None{}} : Maybe<&2, Maybe<&2, S.Of(of)>>}
  %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, [], of), Some{[]}, Sh.turns_nil(of, of)) :
    {Quick.perhaps(S.Of(of), _) == Some{None{}} : Maybe<&2, Maybe<&2, S.Of(of)>>}
  {==}
