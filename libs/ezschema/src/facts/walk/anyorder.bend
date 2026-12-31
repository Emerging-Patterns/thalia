# The walk over a record's members in any order follows the reader: the steps
# its modes are made of.
import Base
import ezjson@1.14.0.0/src/octets.bend as Octets
import ezjson@1.14.0.0/src/parse.bend as Parse
import ezjson@1.14.0.0/src/read.bend as Read
import ezjson@1.14.0.0/src/value.bend as V
import ezjson@1.14.0.0/src/facts/octets/held.bend as Held
import ../../declared.bend as Declared
import ../../quick.bend as Quick
import ../../shape.bend as S
import ../../walk.bend as Walk
import ../../facts/bools.bend as Bools
import ../../facts/text.bend as Text
import ../defs/walked.bend as Walked
import ./frame.bend as Fr
import ./reader.bend as R
import ./words.bend as W
import ./numbers.bend as Nums
import ./texts.bend as T
import ./shapes.bend as Sh
import ./members.bend as M
import ./slots.bend as P
import ./follow.bend as F

# --- the quote that opens a member ---

# where the reading is after the comma, if one is needed, and the quote
def Opening(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +first: Bool,
  +left0: Nat,
  +at0: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  past: Walk.Past
) -> Type:
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      {words == Held.held(tree) : Array<U32>} &
        {R.over(M.between_members(first, pairs, more), R.view(tree, left0, at0))
          == R.over(T.opened(M.key_top(M.base(first, pairs)), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      {words == Held.held(tree) : Array<U32>}

# the quote itself, from where the reading waits for a name
def opening_quote(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +first: Bool,
  +left0: Nat,
  +at0: U32,
  +left: Nat,
  +at: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  +before: {R.over(M.between_members(first, pairs, more), R.view(tree, left0, at0))  # noqa: S003
    == R.over(Read.idle(M.key_top(M.base(first, pairs)), more), R.view(tree, left, at)) : Maybe<&2, V.Json>},
  past: Walk.Past,
  tokened: R.Tokened(tree, left, at, M.key_top(M.base(first, pairs)), more, 7, past)
) -> Opening(tree, first, left0, at0, more, pairs, past):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (same, eq) = tokened
      (same, Equal.trans(Maybe<&2, V.Json>,
        R.over(M.between_members(first, pairs, more), R.view(tree, left0, at0)),
        R.over(Read.idle(M.key_top(M.base(first, pairs)), more), R.view(tree, left, at)),
        R.over(T.opened(M.key_top(M.base(first, pairs)), more), R.view(tree, l, a)), before, eq))
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, _) = tokened
      same

# a later member's quote, after its comma
def opening_later(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  past: Walk.Past,
  tokened: R.Tokened(tree, left, at, Read.Open{Parse.FObj{pairs, "", Parse.SComma{}}}, more, 6, past)
) -> Opening(tree, False{}, left, at, more, pairs, Walk.member.quote(past)):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (+same, eq) = tokened
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Opening(tree, False{}, left, at, more, pairs, Walk.token(Walk.Cur{_, l, a}, 7))
      opening_quote(tree, False{}, left, at, l, a, more, pairs, eq, Walk.token(Walk.Cur{Held.held(tree), l, a}, 7),
        R.token_ok(tree, l, a, M.key_top(pairs), more, 7, {==}))
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, _) = tokened
      same

# the start of a member, wherever the reading stands among them
def opening(  # noqa: L001 only proofs read it
  first: Bool,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json
) -> Opening(tree, first, left, at, more, pairs, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at})):
  match first:
    case True{}:
      opening_quote(tree, True{}, left, at, left, at, more, pairs, {==},
        Walk.token(Walk.Cur{Held.held(tree), left, at}, 7),
        R.token_ok(tree, left, at, M.key_top(V.JNil{}), more, 7, {==}))
    case False{}:
      opening_later(tree, left, at, more, pairs, Walk.token(Walk.Cur{Held.held(tree), left, at}, 6),
        R.token_ok(tree, left, at, Read.Open{Parse.FObj{pairs, "", Parse.SComma{}}}, more, 6, {==}))

# a quote looked for after a comma that wasn't there is not found
def quote_comma(
  past: Walk.Past,
  opened: {M.passed_it(Walk.member.quote(past)) == True{} : Bool}
) -> {M.passed_it(past) == True{} : Bool}:
  match past:
    case Walk.Past{Walk.Cur{_, _, _}, True{}}:
      {==}
    case Walk.Past{Walk.Cur{_, _, _}, False{}}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(opened))

# a later member that was started had its comma
def opening_stops(  # noqa: L001 only proofs read it
  first: Bool,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  opened: {M.passed_it(Walk.member.open(first, Walk.Cur{Held.held(tree), left, at})) == True{} : Bool},
  later: {first == False{} : Bool}
) -> W.Stops(R.view(tree, left, at)):
  match first:
    case True{}:
      Empty.absurd(W.Stops(R.view(tree, left, at)), Bools.impossible(Equal.sym(Bool, True{}, False{}, later)))
    case False{}:
      M.token_stops(tree, left, at, 6, {==},
        quote_comma(Walk.token(Walk.Cur{Held.held(tree), left, at}, 6), opened))

# a field's name, from after the member's quote
def slot_try(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +name: String,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>
) -> M.Tried(tree, left, at, name, T.opened(M.key_top(pairs), more), pairs, more,
  Walk.slot.try(Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}, name)):
  %Equal.sym(Walk.Seen, Walk.look.in(left, Held.held(tree), at),
      Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)}, Nums.looked(tree, left, at)) :
    M.Tried(tree, left, at, name, T.opened(M.key_top(pairs), more), pairs, more,
      Walk.try.lit(Walk.lit.go(name, _, True{}), left, at))
  M.try_close(tree, left, at, name, T.opened(M.key_top(pairs), more), pairs, more, left, at, {==},
    Walk.lit.go(name, Walk.Seen{Held.held(tree), left, at, R.seen.at(tree, left, at)}, True{}),
    M.lit.on(name, tree, left, at))

# --- the end of the members, or more of them ---

# no member is left, and the `}` stands here
def pick_end(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  there: P.Picked(shape, value, slots, [], shape),
  stops: {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  closes: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->{R.over(Read.idle(M.obj_top(first, pairs),  # noqa: S003
    more),
    R.view(tree, left, at)) == R.over(R.passed(4, M.obj_top(first, pairs), more), R.view(tree, l1, a1)) : Maybe<&2,
    V.Json>}
) -> F.PickSpec(tree, shape, skips, first, slots, left, at, value, l1, a1):
  +_done = Read.put.closed(V.JObj{V.reverse(M.base(first, V.JNil{}), V.JNil{})}, [])
  (stops, more => pairs => ([], ({==}, (_e => {==}, (there,
    Equal.trans(Maybe<&2, V.Json>, R.over(M.between_members(first, pairs, more), R.view(tree, left, at)),
      R.over(Read.idle(M.obj_top(first, pairs), more), R.view(tree, left, at)),
      R.over(Read.put.closed(V.JObj{V.reverse(M.base(first, pairs), V.JNil{})}, more), R.view(tree, l1, a1)),
      Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, left, at)),
        M.between_members(first, pairs, more), Read.idle(M.obj_top(first, pairs), more),
        F.between_is(first, pairs, more)),
      Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(M.obj_top(first, pairs), more), R.view(tree, left, at)),
        R.over(R.passed(4, M.obj_top(first, pairs), more), R.view(tree, l1, a1)),
        R.over(Read.put.closed(V.JObj{V.reverse(M.base(first, pairs), V.JNil{})}, more), R.view(tree, l1, a1)),
        closes(more, pairs),
        Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, l1, a1)),
          R.passed(4, M.obj_top(first, pairs), more),
          Read.put.closed(V.JObj{V.reverse(M.base(first, pairs), V.JNil{})}, more),
          F.closes_obj(first, pairs, more)))))))))

# the `}` stands here: what the walk took is what stands for no member
def pick_closed(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  there: {l == l1 : Nat} & {a == a1 : U32} & P.Picked(shape, value, slots, [], shape),
  stops: {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  closes: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->{R.over(Read.idle(M.obj_top(first, pairs),  # noqa: S003
    more),
    R.view(tree, left, at)) == R.over(R.passed(4, M.obj_top(first, pairs), more), R.view(tree, l1, a1)) : Maybe<&2,
    V.Json>}
) -> F.PickSpec(tree, shape, skips, first, slots, left, at, value, l, a):
  (el, p) = there
  (ea, picked) = p
  %Equal.sym(Nat, l, l1, el) : F.PickSpec(tree, shape, skips, first, slots, left, at, value, _, a)
  %Equal.sym(U32, a, a1, ea) : F.PickSpec(tree, shape, skips, first, slots, left, at, value, l1, _)
  pick_end(tree, shape, skips, first, slots, left, at, l1, a1, value, picked, stops, closes)

# the same, at one place
def pick_back_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +lt: Nat,
  +ax: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  step: {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))  # noqa: S003 a premise over one line
    == R.over(M.between_members(first, pairs, more), R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  members: &ms: List<&2, Sh.Mem> -> {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips)
    == True{} : Bool} & (@closed: {skips == False{} : Bool} ->
    {Walked.only(Sh.chain(ms), P.unfilled(shape, slots)) == True{} : Bool}) & P.Picked(shape, value, slots, ms, shape) &
    {R.over(M.between_members(first, pairs, more), R.view(tree, l1, a1))
    == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(first, pairs)), V.JNil{})}, more),
    R.view(tree, lt, ax)) : Maybe<&2, V.Json>}
) -> &ms: List<&2, Sh.Mem> ->
    {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips) == True{} : Bool} &
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), P.unfilled(shape, slots))
      == True{} : Bool}) &
    P.Picked(shape, value, slots, ms, shape) &
    {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))
      == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(first, pairs)), V.JNil{})}, more),
        R.view(tree, lt, ax)) : Maybe<&2, V.Json>}:
  (+ms, p) = members
  (keys, p2) = p
  (closed, p3) = p2
  (picked, chain) = p3
  (ms, (keys, (closed, (picked, Equal.trans(Maybe<&2, V.Json>,
    R.over(M.between_members(first, pairs, more), R.view(tree, left, at)),
    R.over(M.between_members(first, pairs, more), R.view(tree, l1, a1)),
    R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(first, pairs)), V.JNil{})}, more), R.view(tree, lt, ax)),
    step, chain)))))

# members read from past the blanks are read from before them
def pick_back(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  back: W.Stops(R.view(tree, l1, a1)) -> W.Stops(R.view(tree, left, at)),
  spec: F.PickSpec(tree, shape, skips, first, slots, l1, a1, value, l, a),
  blanks: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->{R.over(Read.idle(M.obj_top(first, pairs),  # noqa: S003
    more),
    R.view(tree, left, at)) == R.over(Read.idle(M.obj_top(first, pairs), more), R.view(tree, l1, a1)) : Maybe<&2,
    V.Json>}
) -> F.PickSpec(tree, shape, skips, first, slots, left, at, value, l, a):
  (later, members) = spec
  (e => back(later(e)), more => pairs => pick_back_at(tree, shape, skips, first, slots, left, at, l1, a1, value, l, a,
    more, pairs, F.between_same(tree, first, pairs, more, left, at, l1, a1, blanks(more, pairs)),
    members(more, pairs)))

# the members left, by whether a `}` was passed
def pick_past(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  past: Walk.Past,
  tokened: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->  # noqa: S003 a premise over one line
    R.Tokened(tree, left, at, M.obj_top(first, pairs), more, 4, past),
  stops: {M.passed_it(past) == True{} : Bool} -> W.Stops(R.view(tree, left, at)),
  back: F.Back(tree, left, at, past),
  out: Walk.Out<S.Of(shape)>,
  done: F.Claim(tree, Walk.Pick{shape, skips, first, slots, past}, out)
) -> F.Done(S.Of(shape), tree, out, v => l => a => F.PickSpec(tree, shape, skips, first, slots, left, at, v, l, a)):
  match past:
    case Walk.Past{Walk.Cur{words, +l1, +a1}, True{}}:
      F.done_map(S.Of(shape), tree, out,
        v => l => a => {l == l1 : Nat} & {a == a1 : U32} & P.Picked(shape, v, slots, [], shape),
        v => l => a => F.PickSpec(tree, shape, skips, first, slots, left, at, v, l, a),
        v => l => a => there => pick_closed(tree, shape, skips, first, slots, left, at, l1, a1, v, l, a, there,
          _e => stops({==}),
          more => pairs => F.token_eq(tree, left, at, words, l1, a1, Read.idle(M.obj_top(first, pairs), more),
            R.passed(4, M.obj_top(first, pairs), more), tokened(more, pairs))),
        done)
    case Walk.Past{Walk.Cur{words, +l1, +a1}, False{}}:
      F.done_map(S.Of(shape), tree, out,
        v => l => a => F.PickSpec(tree, shape, skips, first, slots, l1, a1, v, l, a),
        v => l => a => F.PickSpec(tree, shape, skips, first, slots, left, at, v, l, a),
        v => l => a => spec => pick_back(tree, shape, skips, first, slots, left, at, l1, a1, v, l, a, back, spec,
          more => pairs => F.token_eq(tree, left, at, words, l1, a1, Read.idle(M.obj_top(first, pairs), more),
            Read.idle(M.obj_top(first, pairs), more), tokened(more, pairs))),
        done)

# and once the members after it are known
def member_fin(  # noqa: L001,S009,S010 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +filled: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  +lq: Nat,
  +aq: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +lt: Nat,
  +ax: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  +key: String,
  +json: V.Json,
  opened: {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))  # noqa: S003 a premise over one line
    == R.over(T.opened(M.key_top(M.base(first, pairs)), more), R.view(tree, lq, aq)) : Maybe<&2, V.Json>},
  read: {R.over(T.opened(M.key_top(M.base(first, pairs)), more), R.view(tree, lq, aq))
    == R.over(M.between_members(False{}, V.JPair{key, json, M.base(first, pairs)}, more),
    R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  has: {Declared.has(key, Declared.names(shape)) == True{} : Bool},
  without: {Walked.without(key, P.unfilled(shape, slots)) == P.unfilled(shape, filled) : List<&2, String>},
  open: {Declared.has(key, P.unfilled(shape, slots)) == True{} : Bool},
  transfer: @+record: S.Shape -> @+ms: List<&2, Sh.Mem> -> @+value: S.Of(shape) ->
    @got: P.Picked(shape, value, filled, ms, record) -> P.Picked(shape, value, slots, Sh.Mem{key, json} <> ms, record),
  got: &ms: List<&2, Sh.Mem> -> {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips) == True{} : Bool} &
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), P.unfilled(shape, filled)) == True{} : Bool}) &
    P.Picked(shape, value, filled, ms, shape) & {R.over(M.between_members(False{},
    V.JPair{key, json, M.base(first, pairs)}, more), R.view(tree, l1, a1))
    == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, V.JPair{key, json, M.base(first, pairs)}), V.JNil{})}, more),
    R.view(tree, lt, ax)) : Maybe<&2, V.Json>}
) -> &ms: List<&2, Sh.Mem> ->
    {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips) == True{} : Bool} &
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), P.unfilled(shape, slots))
      == True{} : Bool}) &
    P.Picked(shape, value, slots, ms, shape) &
    {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))
      == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(first, pairs)), V.JNil{})}, more),
        R.view(tree, lt, ax)) : Maybe<&2, V.Json>}:
  (+ms, q) = got
  (keys, q2) = q
  (closed, q3) = q2
  (picked, chain) = q3
  +extra = {Bool.and(skips, Bool.not(Declared.has(key, Declared.names(shape)))) : Bool}
  (Sh.Mem{key, json} <> ms, (Bools.both(Bool.or(Declared.has(key, Declared.names(shape)), extra),
      Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips),
      Bools.or_left(Declared.has(key, Declared.names(shape)), extra, has), keys),
    (e => Bools.both(Declared.has(key, P.unfilled(shape, slots)),
        Walked.only(Sh.chain(ms), Walked.without(key, P.unfilled(shape, slots))), open,
        %Equal.sym(List<&2, String>, Walked.without(key, P.unfilled(shape, slots)), P.unfilled(shape, filled),
            without) :
          {Walked.only(Sh.chain(ms), _) == True{} : Bool}
        closed(e)),
      (transfer(shape, ms, value, picked),
        Equal.trans(Maybe<&2, V.Json>, R.over(M.between_members(first, pairs, more), R.view(tree, left, at)),
          R.over(M.between_members(False{}, V.JPair{key, json, M.base(first, pairs)}, more), R.view(tree, l1, a1)),
          R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(Sh.Mem{key, json} <> ms, M.base(first, pairs)), V.JNil{})},
            more), R.view(tree, lt, ax)),
          Equal.trans(Maybe<&2, V.Json>, R.over(M.between_members(first, pairs, more), R.view(tree, left, at)),
            R.over(T.opened(M.key_top(M.base(first, pairs)), more), R.view(tree, lq, aq)),
            R.over(M.between_members(False{}, V.JPair{key, json, M.base(first, pairs)}, more), R.view(tree, l1, a1)),
            opened, read),
          chain)))))

# the same, at one place
def member_at(  # noqa: L001,S009,S010 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +filled: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  +lq: Nat,
  +aq: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +lt: Nat,
  +ax: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  opened: {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))  # noqa: S003 a premise over one line
    == R.over(T.opened(M.key_top(M.base(first, pairs)), more), R.view(tree, lq, aq)) : Maybe<&2, V.Json>},
  stops: W.Stops(R.view(tree, l1, a1)),
  put: &key: String -> &json: V.Json -> (@stops: W.Stops(R.view(tree, l1, a1)) ->
    {R.over(T.opened(M.key_top(M.base(first, pairs)), more), R.view(tree, lq, aq))
    == R.over(M.between_members(False{}, V.JPair{key, json, M.base(first, pairs)}, more),
    R.view(tree, l1, a1)) : Maybe<&2, V.Json>}) & {Declared.has(key, Declared.names(shape)) == True{} : Bool} &
    {Walked.without(key, P.unfilled(shape, slots)) == P.unfilled(shape, filled) : List<&2, String>} &
    {Declared.has(key, P.unfilled(shape, slots)) == True{} : Bool} &
    (@+record: S.Shape -> @+ms: List<&2, Sh.Mem> -> @+value: S.Of(shape) ->
    @got: P.Picked(shape, value, filled, ms, record) -> P.Picked(shape, value, slots, Sh.Mem{key, json} <> ms, record)),
  members: @+b: V.Json -> &ms: List<&2, Sh.Mem> -> {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips)
    == True{} : Bool} & (@closed: {skips == False{} : Bool} ->
    {Walked.only(Sh.chain(ms), P.unfilled(shape, filled)) == True{} : Bool}) &
    P.Picked(shape, value, filled, ms, shape) & {R.over(M.between_members(False{}, b, more), R.view(tree, l1, a1))
    == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, b), V.JNil{})}, more), R.view(tree, lt, ax)) : Maybe<&2,
    V.Json>}
) -> &ms: List<&2, Sh.Mem> ->
    {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips) == True{} : Bool} &
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), P.unfilled(shape, slots))
      == True{} : Bool}) &
    P.Picked(shape, value, slots, ms, shape) &
    {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))
      == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(first, pairs)), V.JNil{})}, more),
        R.view(tree, lt, ax)) : Maybe<&2, V.Json>}:
  (+key, p0) = put
  (+json, p1) = p0
  (read, p2) = p1
  (has, p3) = p2
  (without, p4) = p3
  (open, transfer) = p4
  member_fin(tree, shape, skips, first, slots, filled, left, at, lq, aq, l1, a1, value, lt, ax, more, pairs, key, json,
    opened, read(stops), has, without, open, transfer, members(V.JPair{key, json, M.base(first, pairs)}))

# --- a member given to a field, or skipped ---

# the members from before a member that a field took
def pick_member(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +filled: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  +lq: Nat,
  +aq: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  opened: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->{R.over(M.between_members(first, pairs,  # noqa: S003
    more),
    R.view(tree, left, at)) == R.over(T.opened(M.key_top(M.base(first, pairs)), more), R.view(tree, lq, aq)) : Maybe<&2,
    V.Json>},
  stops: {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  put: F.PutSpec(tree, shape, slots, lq, aq, filled, l1, a1),
  rest: F.PickSpec(tree, shape, skips, False{}, filled, l1, a1, value, l, a)
) -> F.PickSpec(tree, shape, skips, first, slots, left, at, value, l, a):
  (later, members) = rest
  (stops, more => pairs => member_at(tree, shape, skips, first, slots, filled, left, at, lq, aq, l1, a1, value, l, a,
    more, pairs, opened(more, pairs), later({==}), put(more, M.base(first, pairs)), b => members(more, b)))

# and once the members after it are known
def skipped_fin(  # noqa: L001,S009,S010 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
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
  +key: String,
  +val: V.Json,
  +unknown: {Declared.has(key, Declared.names(shape)) == False{} : Bool},
  step: {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))  # noqa: S003 a premise over one line
    == R.over(M.between_members(False{}, V.JPair{key, val, M.base(first, pairs)}, more),
    R.view(tree, l1, a1)) : Maybe<&2, V.Json>},
  got: &ms: List<&2, Sh.Mem> -> {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips) == True{} : Bool} &
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), P.unfilled(shape, slots)) == True{} : Bool}) &
    P.Picked(shape, value, slots, ms, shape) & {R.over(M.between_members(False{},
    V.JPair{key, val, M.base(first, pairs)}, more), R.view(tree, l1, a1))
    == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, V.JPair{key, val, M.base(first, pairs)}), V.JNil{})}, more),
    R.view(tree, lt, ax)) : Maybe<&2, V.Json>}
) -> &ms: List<&2, Sh.Mem> ->
    {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips) == True{} : Bool} &
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), P.unfilled(shape, slots))
      == True{} : Bool}) &
    P.Picked(shape, value, slots, ms, shape) &
    {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))
      == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(first, pairs)), V.JNil{})}, more),
        R.view(tree, lt, ax)) : Maybe<&2, V.Json>}:
  (+ms, q) = got
  (keys, q2) = q
  (_, q3) = q2
  (picked, chain) = q3
  +has = {Declared.has(key, Declared.names(shape)) : Bool}
  +extra = {Bool.and(skips, Bool.not(Declared.has(key, Declared.names(shape)))) : Bool}
  +passes = {%Equal.sym(Bool, skips, True{}, yes) :
      {Bool.and(_, Bool.not(Declared.has(key, Declared.names(shape)))) == True{} : Bool}
    %Equal.sym(Bool, Declared.has(key, Declared.names(shape)), False{}, unknown) :
      {Bool.and(True{}, Bool.not(_)) == True{} : Bool}
    {==}
    : {Bool.and(skips, Bool.not(Declared.has(key, Declared.names(shape)))) == True{} : Bool}}
  (Sh.Mem{key, val} <> ms, (Bools.both(Bool.or(has, extra),
      Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips), Bools.or_right(has, extra, passes), keys),
    (e => Empty.absurd(
        {Walked.only(Sh.chain(Sh.Mem{key, val} <> ms), P.unfilled(shape, slots)) == True{} : Bool},
        Bools.impossible(Equal.trans(Bool, False{}, skips, True{}, Equal.sym(Bool, skips, False{}, e), yes))),
      (P.picked_skip(shape, value, slots, ms, shape, key, val, unknown, Sh.within_self(Declared.names(shape)), picked),
        Equal.trans(Maybe<&2, V.Json>, R.over(M.between_members(first, pairs, more), R.view(tree, left, at)),
          R.over(M.between_members(False{}, V.JPair{key, val, M.base(first, pairs)}, more), R.view(tree, l1, a1)),
          R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(Sh.Mem{key, val} <> ms, M.base(first, pairs)), V.JNil{})},
            more), R.view(tree, lt, ax)), step, chain)))))

# the same, at one place
def skipped_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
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
  took: M.Took(tree, left, at, Declared.names(shape), M.between_members(first, pairs, more), M.base(first,  # noqa: S003
    pairs), more,
    l1, a1, True{}),
  members: @+b: V.Json -> &ms: List<&2, Sh.Mem> -> {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips)
    == True{} : Bool} & (@closed: {skips == False{} : Bool} ->
    {Walked.only(Sh.chain(ms), P.unfilled(shape, slots)) == True{} : Bool}) & P.Picked(shape, value, slots, ms, shape) &
    {R.over(M.between_members(False{}, b, more), R.view(tree, l1, a1))
    == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, b), V.JNil{})}, more), R.view(tree, lt, ax)) : Maybe<&2,
    V.Json>}
) -> &ms: List<&2, Sh.Mem> ->
    {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips) == True{} : Bool} &
    (@closed: {skips == False{} : Bool} -> {Walked.only(Sh.chain(ms), P.unfilled(shape, slots))
      == True{} : Bool}) &
    P.Picked(shape, value, slots, ms, shape) &
    {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))
      == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(first, pairs)), V.JNil{})}, more),
        R.view(tree, lt, ax)) : Maybe<&2, V.Json>}:
  (+key, p) = took
  (+val, p2) = p
  (+unknown, step) = p2
  skipped_fin(tree, shape, skips, first, slots, left, at, l1, a1, value, lt, ax, more, pairs, yes, key, val, unknown,
    step, members(V.JPair{key, val, M.base(first, pairs)}))

# the members from before a member that no field names
def pick_skipped(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  +yes: {skips == True{} : Bool},
  took: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->  # noqa: S003 a premise over one line
    M.Took(tree, left, at, Declared.names(shape), M.between_members(first, pairs, more), M.base(first, pairs), more, l1,
    a1, True{}),
  stops: {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  rest: F.PickSpec(tree, shape, skips, False{}, slots, l1, a1, value, l, a)
) -> F.PickSpec(tree, shape, skips, first, slots, left, at, value, l, a):
  (_, members) = rest
  (stops, more => pairs => skipped_at(tree, shape, skips, first, slots, left, at, l1, a1, value, l, a, more, pairs,
    yes, took(more, pairs), b => members(more, b)))

# the same, at one place
def fields_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +left: Nat,
  +at: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  members: &ms: List<&2, Sh.Mem> -> {Sh.keys(ms, Declared.names(shape), Declared.names(shape), skips)  # noqa: S003
    == True{} : Bool} & (@closed: {skips == False{} : Bool} ->
    {Walked.only(Sh.chain(ms), P.unfilled(shape, Walk.unread(shape))) == True{} : Bool}) &
    P.Picked(shape, value, Walk.unread(shape), ms, shape) &
    {R.over(M.between_members(True{}, pairs, more), R.view(tree, left, at))
    == R.over(Read.put.closed(V.JObj{V.reverse(Sh.push(ms, M.base(True{}, pairs)), V.JNil{})}, more),
    R.view(tree, l, a)) : Maybe<&2, V.Json>}
) -> F.Membered(tree, shape, shape, skips, True{}, left, at, value, l, a, more, pairs):
  (+ms, p) = members
  (keys, p2) = p
  (closed, p3) = p2
  (picked, chain) = p3
  (ms, (keys, (e => %P.unfilled_unread(shape) : {Walked.only(Sh.chain(ms), _) == True{} : Bool}
      closed(e),
    (vs => P.picked_reads(shape, ms, shape, value, picked, vs), chain))))

# --- a record read from its `{` in any order ---

# with nothing read before, the members are the record's
def pick_fields(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +left: Nat,
  +at: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  spec: F.PickSpec(tree, shape, skips, True{}, Walk.unread(shape), left, at, value, l, a)
) -> F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, value, l, a):
  (later, members) = spec
  (later, more => pairs => fields_at(tree, shape, skips, left, at, value, l, a, more, pairs, members(more, pairs)))

# the words a place holds
def cur_words(st: Walk.Cur) -> Array<U32>:  # noqa: L001 only proofs read it
  match st:
    case Walk.Cur{words, _, _}:
      words

# a walk that failed at a name says nothing
def strayed_done(  # noqa: L001 only proofs read it
  -A: Data,
  +tree: Held.Tree,
  st: Walk.Cur,
  words: {cur_words(st) == Held.held(tree) : Array<U32>},
  -spec: A -> Nat -> U32 -> Type
) -> F.Done(A, tree, Walk.strayed(A, st), spec):
  match st:
    case Walk.Cur{_, _, _}:
      (words, Unit{})

# --- a member at the field that has its name, or past it ---

# what a member put among these fields says, at one place
def Placed(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +slots: Walk.Slots(shape),
  +lq: Nat,
  +aq: U32,
  +filled: Walk.Slots(shape),
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json
) -> Type:
  &key: String -> &json: V.Json ->
    (@stops: W.Stops(R.view(tree, l, a)) ->
      {R.over(T.opened(M.key_top(pairs), more), R.view(tree, lq, aq))
        == R.over(M.between_members(False{}, V.JPair{key, json, pairs}, more), R.view(tree, l, a))
        : Maybe<&2, V.Json>}) &
    {Declared.has(key, Declared.names(shape)) == True{} : Bool} &
    {Walked.without(key, P.unfilled(shape, slots)) == P.unfilled(shape, filled) : List<&2, String>} &
    {Declared.has(key, P.unfilled(shape, slots)) == True{} : Bool} &
    (@+record: S.Shape -> @+ms: List<&2, Sh.Mem> -> @+value: S.Of(shape) ->
      @got: P.Picked(shape, value, filled, ms, record) ->
        P.Picked(shape, value, slots, Sh.Mem{key, json} <> ms, record))

# the field's name differs from one of a later field's
def apart(
  +name: String,
  +key: String,
  +names: List<&2, String>,
  free: {Declared.has(name, names) == False{} : Bool},
  among: {Declared.has(key, names) == True{} : Bool}
) -> {String.eq(name, key) == False{} : Bool}:
  Sh.differ(String.eq(name, key), name, key, names, {==}, free, among)

# and as ezjson compares them
def apart_found(
  +name: String,
  +key: String,
  +names: List<&2, String>,
  free: {Declared.has(name, names) == False{} : Bool},
  among: {Declared.has(key, names) == True{} : Bool}
) -> {V.find.eq(key, name) == False{} : Bool}:
  Sh.not_one.rev(key, name, names, among, free)

# a slot filled before, passed
def passed_filled(  # noqa: L001,S009 only proofs read it
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +x: S.Held(presence, S.Of(of)),
  +others: Walk.Slots(rest),
  +filled: Walk.Slots(rest),
  +key: String,
  +json: V.Json,
  +no: {V.find.eq(key, name) == False{} : Bool},
  +record: S.Shape,
  +ms: List<&2, Sh.Mem>,
  value: S.Of(S.Row{name, says, presence, of, rest}),
  got: P.Picked(S.Row{name, says, presence, of, rest}, value, (Some{x}, filled), ms, record),
  later: @+ms: List<&2, Sh.Mem> -> @+value: S.Of(rest) -> @got: P.Picked(rest, value, filled, ms,  # noqa: S003
    record) ->
    P.Picked(rest, value, others, Sh.Mem{key, json} <> ms, record)
) -> P.Picked(S.Row{name, says, presence, of, rest}, value, (Some{x}, others), Sh.Mem{key, json} <> ms, record):
  match value:
    case Tuple{+h, +after}:
      (eq, p) = got
      (free, after_) = p
      (eq, (P.pass_free(name, key, json, ms, no, free), later(ms, after, after_)))

# an empty slot, passed
def passed_empty(  # noqa: L001,S009 only proofs read it
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  +filled: Walk.Slots(rest),
  +key: String,
  +json: V.Json,
  +no: {V.find.eq(key, name) == False{} : Bool},
  +record: S.Shape,
  +ms: List<&2, Sh.Mem>,
  value: S.Of(S.Row{name, says, presence, of, rest}),
  got: P.Picked(S.Row{name, says, presence, of, rest}, value, (None{}, filled), ms, record),
  later: @+ms: List<&2, Sh.Mem> -> @+value: S.Of(rest) -> @got: P.Picked(rest, value, filled, ms,  # noqa: S003
    record) ->
    P.Picked(rest, value, others, Sh.Mem{key, json} <> ms, record)
) -> P.Picked(S.Row{name, says, presence, of, rest}, value, (None{}, others), Sh.Mem{key, json} <> ms, record):
  match value:
    case Tuple{+h, +after}:
      (holds, after_) = got
      P.pick_pass(name, presence, of, rest, others, key, json, ms, record, h, after, no, holds,
        later(Sh.drop(ms, name), after, after_))

# the slot the member filled
def filled_here(  # noqa: L001,S009 only proofs read it
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  +x: S.Held(presence, S.Of(of)),
  +json: V.Json,
  holds: {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of),  # noqa: S003
    Some{json}), of))
    == Some{x} : Maybe<&2, S.Held(presence, S.Of(of))>},
  +record: S.Shape,
  +ms: List<&2, Sh.Mem>,
  value: S.Of(S.Row{name, says, presence, of, rest}),
  got: P.Picked(S.Row{name, says, presence, of, rest}, value, (Some{x}, others), ms, record)
) -> P.Picked(S.Row{name, says, presence, of, rest}, value, (None{}, others), Sh.Mem{name, json} <> ms, record):
  match value:
    case Tuple{+h, +after}:
      (eq, p) = got
      (_, after_) = p
      P.pick_here(name, presence, of, rest, others, json, ms, record, h, after,
        Equal.trans(Maybe<&2, S.Held(presence, S.Of(of))>,
          Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), Some{json}), of)),
            Some{x},
          Some{h}, holds,
          Equal.cong(S.Held(presence, S.Of(of)), Maybe<&2, S.Held(presence, S.Of(of))>, v => Some{v}, x, h,
            Equal.sym(S.Held(presence, S.Of(of)), h, x, eq))),
        after_)

# a field with its slot filled before: the member went further on
def level_filled(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +taken: S.Held(presence, S.Of(of)),
  +others: Walk.Slots(rest),
  +filled: Walk.Slots(rest),
  +lq: Nat,
  +aq: U32,
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  +free: {Declared.has(name, Declared.names(rest)) == False{} : Bool},
  put: Placed(tree, rest, others, lq, aq, filled, l, a, more, pairs)
) -> Placed(tree, S.Row{name, says, presence, of, rest}, (Some{taken}, others), lq, aq, (Some{taken}, filled), l, a,
  more, pairs):
  (+key, p0) = put
  (+json, p1) = p0
  (read, p2) = p1
  (+has, p3) = p2
  (without, p4) = p3
  (open, later) = p4
  +no = {apart_found(name, key, Declared.names(rest), free, has) : {V.find.eq(key, name) == False{} : Bool}}
  (key, (json, (read, (Bools.or_right(String.eq(key, name), Declared.has(key, Declared.names(rest)), has),
    (without, (open,
      record => ms => value => got => passed_filled(name, says, presence, of, rest, taken, others,
        filled, key, json, no,
        record, ms, value, got, after_ms => after_value => after_got => later(record, after_ms, after_value,
          after_got))))))))

# a field with an empty slot that the member's name is not: it went further on
def level_empty(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  +filled: Walk.Slots(rest),
  +lq: Nat,
  +aq: U32,
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  +free: {Declared.has(name, Declared.names(rest)) == False{} : Bool},
  put: Placed(tree, rest, others, lq, aq, filled, l, a, more, pairs)
) -> Placed(tree, S.Row{name, says, presence, of, rest}, (None{}, others), lq, aq, (None{}, filled), l, a, more, pairs):
  (+key, p0) = put
  (+json, p1) = p0
  (read, p2) = p1
  (+has, p3) = p2
  (without, p4) = p3
  (open, later) = p4
  +no = {apart_found(name, key, Declared.names(rest), free, has) : {V.find.eq(key, name) == False{} : Bool}}
  +differ = {apart(name, key, Declared.names(rest), free, has) : {String.eq(name, key) == False{} : Bool}}
  +all = {P.unfilled(rest, others) : List<&2, String>}
  (key, (json, (read, (Bools.or_right(String.eq(key, name), Declared.has(key, Declared.names(rest)), has),
    (%Equal.sym(Bool, String.eq(name, key), False{}, differ) :
        {Bool.pick(List<&2, String>, _, all, name <> Walked.without(key, all)) == name <> P.unfilled(rest, filled)
          : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>, ns => name <> ns, Walked.without(key, all),
        P.unfilled(rest, filled), without),
      (Bools.or_right(String.eq(key, name), Declared.has(key, all), open),
      record => ms => value => got => passed_empty(name, says, presence, of, rest, others, filled, key, json, no,
        record, ms, value, got, after_ms => after_value => after_got => later(record, after_ms, after_value,
          after_got))))))))

# the field whose name the member has, once its value was read
def level_here(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  +taken: S.Held(presence, S.Of(of)),
  +lq: Nat,
  +aq: U32,
  +l2: Nat,
  +a2: U32,
  +l: Nat,
  +a: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  met: {R.over(T.opened(M.key_top(pairs), more), R.view(tree, lq, aq))  # noqa: S003 a premise over one line
    == R.over(M.value_state(pairs, name, more), R.view(tree, l2, a2)) : Maybe<&2, V.Json>},
  slot: F.Slot(tree, name, presence, of, l2, a2, taken, l, a, more, pairs)
) -> Placed(tree, S.Row{name, says, presence, of, rest}, (None{}, others), lq, aq, (Some{taken}, others), l, a, more,
  pairs):
  (+json, p) = slot
  (holds, chain) = p
  +all = {P.unfilled(rest, others) : List<&2, String>}
  (name, (json, (stops => Equal.trans(Maybe<&2, V.Json>,
      R.over(T.opened(M.key_top(pairs), more), R.view(tree, lq, aq)),
      R.over(M.value_state(pairs, name, more), R.view(tree, l2, a2)),
      R.over(M.between_members(False{}, V.JPair{name, json, pairs}, more), R.view(tree, l, a)), met, chain(stops)),
    (Bools.or_left(String.eq(name, name), Declared.has(name, Declared.names(rest)), Text.text_same(name)),
      (%Equal.sym(Bool, String.eq(name, name), True{}, Text.text_same(name)) :
          {Bool.pick(List<&2, String>, _, all, name <> Walked.without(name, all)) == all : List<&2, String>}
        {==},
        (Bools.or_left(String.eq(name, name), Declared.has(name, all), Text.text_same(name)),
        record => ms => value => got => filled_here(name, says, presence, of, rest, others, taken, json, holds, record,
          ms, value, got)))))))

# --- what the modes that give a member to a field take ---

# a member given further on, past a slot filled before
def put_filled(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +x: S.Held(presence, S.Of(of)),
  +others: Walk.Slots(rest),
  +lq: Nat,
  +aq: U32,
  +ok: Bool,
  +free: {Declared.has(name, Declared.names(rest)) == False{} : Bool},
  out: Walk.Out<Walk.Slots(rest)>,
  done: F.Done(Walk.Slots(rest), tree, out, v => l => a => {ok == True{} : Bool} &  # noqa: S003 a premise over one line
    F.PutSpec(tree, rest, others, lq, aq, v, l, a))
) -> F.Done(Walk.Slots(S.Row{name, says, presence, of, rest}), tree,
  Walk.stored.kept(S.Held(presence, S.Of(of)), Walk.Slots(rest), x, out),
  v => l => a => {ok == True{} : Bool} & F.PutSpec(tree, S.Row{name, says, presence, of, rest}, (Some{x}, others), lq,
  aq, v, l, a)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      (same, _) = done
      (same, Unit{})
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+filled}}:
      (same, spec) = done
      (okay, put) = spec
      (same, (okay, more => pairs => level_filled(tree, name, says, presence, of, rest, x, others, filled, lq, aq, l, a,
        more, pairs, free, put(more, pairs))))

# the member did not have the field's name: the field's slot stays empty
def hit_no(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  +left: Nat,
  +at: U32,
  out: Walk.Out<Walk.Slots(rest)>,
  done: F.Done(Walk.Slots(rest), tree, out, v => l => a => {True{} == True{} : Bool} &  # noqa: S003
    F.PutSpec(tree, rest, others, left, at, v, l, a))
) -> F.Done(Sigma<&2, &2, Maybe<&2, S.Held(presence, S.Of(of))>, _ => Walk.Slots(rest)>, tree,
  Walk.pair(Maybe<&2, S.Held(presence, S.Of(of))>, Walk.Slots(rest), None{}, out),
  v => l => a => F.HitAt(tree, False{}, presence, of, rest, others, left, at, v, l, a)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      (same, _) = done
      (same, Unit{})
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+filled}}:
      (same, spec) = done
      (_, put) = spec
      (same, ({==}, put))

# it had: the value read is the slot's
def hit_yes(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Held(presence, S.Of(of))>,
  done: F.Done(S.Held(presence, S.Of(of)), tree, out, x => l => a => @+name: String -> @+more: List<&2,  # noqa: S003
    Parse.Frame> -> @+pairs: V.Json -> F.Slot(tree, name, presence, of, left, at, x, l, a, more, pairs))
) -> F.Done(Sigma<&2, &2, Maybe<&2, S.Held(presence, S.Of(of))>, _ => Walk.Slots(rest)>, tree,
  Walk.stored(S.Held(presence, S.Of(of)), Walk.Slots(rest), out, others),
  v => l => a => F.HitAt(tree, True{}, presence, of, rest, others, left, at, v, l, a)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      (same, _) = done
      (same, Unit{})
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+x}}:
      (same, slot) = done
      (same, (x, ({==}, ({==}, slot))))

# and where one that did not
def missed_of(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +name: String,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  tried: M.Tried(tree, left, at, name, T.opened(M.key_top(pairs), more), pairs, more,  # noqa: S003
    Walk.Try{Walk.Cur{words, l, a}, False{}})
) -> {l == left : Nat} & {a == at : U32}:
  (_, there) = tried
  there

# where a try that met the name leaves the reading
def met_of(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +name: String,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  tried: M.Tried(tree, left, at, name, T.opened(M.key_top(pairs), more), pairs, more,  # noqa: S003
    Walk.Try{Walk.Cur{words, l, a}, True{}})
) -> {R.over(T.opened(M.key_top(pairs), more), R.view(tree, left, at))
  == R.over(M.value_state(pairs, name, more), R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  (_, met) = tried
  met

# the field's slot stayed empty, and the member went further on from the same place
def put_missed(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  +filled: Walk.Slots(rest),
  +lq: Nat,
  +aq: U32,
  +l2: Nat,
  +a2: U32,
  +l: Nat,
  +a: U32,
  +free: {Declared.has(name, Declared.names(rest)) == False{} : Bool},
  there: {l2 == lq : Nat} & {a2 == aq : U32},
  put: F.PutSpec(tree, rest, others, l2, a2, filled, l, a)
) -> F.PutSpec(tree, S.Row{name, says, presence, of, rest}, (None{}, others), lq, aq, (None{}, filled), l, a):
  (el, ea) = there
  more => pairs => level_empty(tree, name, says, presence, of, rest, others, filled, lq, aq, l, a, more, pairs, free,
    %el : Placed(tree, rest, others, _, aq, filled, l, a, more, pairs)
    %ea : Placed(tree, rest, others, l2, _, filled, l, a, more, pairs)
    put(more, pairs))

# what a mode says of a member, by whether it had the name of the field it was at
def put_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  +lq: Nat,
  +aq: U32,
  +l2: Nat,
  +a2: U32,
  +hit: Bool,
  value: Sigma<&2, &2, Maybe<&2, S.Held(presence, S.Of(of))>, _ => Walk.Slots(rest)>,
  +lt: Nat,
  +ax: U32,
  +free: {Declared.has(name, Declared.names(rest)) == False{} : Bool},
  -words: Array<U32>,
  tried: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->  # noqa: S003 a premise over one line
    M.Tried(tree, lq, aq, name, T.opened(M.key_top(pairs), more), pairs, more, Walk.Try{Walk.Cur{words, l2, a2}, hit}),
  spec: F.HitAt(tree, hit, presence, of, rest, others, l2, a2, value, lt, ax)
) -> F.PutSpec(tree, S.Row{name, says, presence, of, rest}, (None{}, others), lq, aq, value, lt, ax):
  match hit value:
    case True{} Tuple{+slot, +filled}:
        (+x, p) = spec
        (+se, p2) = p
        (+fe, slots) = p2
        %Equal.sym(Maybe<&2, S.Held(presence, S.Of(of))>, slot, Some{x}, se) :
          F.PutSpec(tree, S.Row{name, says, presence, of, rest}, (None{}, others), lq, aq, (_, filled), lt, ax)
        %Equal.sym(Walk.Slots(rest), filled, others, fe) :
          F.PutSpec(tree, S.Row{name, says, presence, of, rest}, (None{}, others), lq, aq, (Some{x}, _), lt, ax)
        more => pairs => level_here(tree, name, says, presence, of, rest, others, x, lq, aq, l2, a2,
          lt, ax, more, pairs,
          met_of(tree, lq, aq, name, more, pairs, words, l2, a2, tried(more, pairs)), slots(name, more, pairs))
    case False{} Tuple{+slot, +filled}:
      (+se, put) = spec
      %Equal.sym(Maybe<&2, S.Held(presence, S.Of(of))>, slot, None{}, se) :
        F.PutSpec(tree, S.Row{name, says, presence, of, rest}, (None{}, others), lq, aq, (_, filled), lt, ax)
      put_missed(tree, name, says, presence, of, rest, others, filled, lq, aq, l2, a2, lt, ax, free,
        missed_of(tree, lq, aq, name, [], V.JNil{}, words, l2, a2, tried([], V.JNil{})), put)

# a member looked at for the field whose name was tried
def put_try(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  +lq: Nat,
  +aq: U32,
  +free: {Declared.has(name, Declared.names(rest)) == False{} : Bool},
  try: Walk.Try,
  tried: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->  # noqa: S003 a premise over one line
    M.Tried(tree, lq, aq, name, T.opened(M.key_top(pairs), more), pairs, more, try),
  out: Walk.Out<Sigma<&2, &2, Maybe<&2, S.Held(presence, S.Of(of))>, _ => Walk.Slots(rest)>>,
  done: F.Claim(tree, Walk.Hit{presence, of, rest, others, try}, out)
) -> F.Done(Walk.Slots(S.Row{name, says, presence, of, rest}), tree, out,
  v => l => a => {True{} == True{} : Bool} & F.PutSpec(tree, S.Row{name, says, presence, of, rest}, (None{}, others),
  lq, aq, v, l, a)):
  match try:
    case Walk.Try{Walk.Cur{words, +l2, +a2}, +hit}:
      F.done_map(Walk.Slots(S.Row{name, says, presence, of, rest}), tree, out,
        v => l => a => F.HitAt(tree, hit, presence, of, rest, others, l2, a2, v, l, a),
        v => l => a => {True{} == True{} : Bool} &
          F.PutSpec(tree, S.Row{name, says, presence, of, rest}, (None{}, others), lq, aq, v, l, a),
        v => l => a => spec => ({==}, put_at(tree, name, says, presence, of, rest, others, lq, aq, l2, a2, hit, v, l, a,
          free, words, tried, spec)),
        done)

# where a token was looked for
def past_cur(past: Walk.Past) -> Walk.Cur:  # noqa: L001 only proofs read it
  match past:
    case Walk.Past{st, _}:
      st

# --- the modes from the start of a member ---

# the words stay with the quote that opens a member
def open_words(
  +tree: Held.Tree,
  +first: Bool,
  +left: Nat,
  +at: U32,
  past: Walk.Past,
  nil: Opening(tree, first, left, at, [], V.JNil{}, past)
) -> {cur_words(past_cur(past)) == Held.held(tree) : Array<U32>}:
  match past:
    case Walk.Past{Walk.Cur{_, _, _}, True{}}:
      (same, _) = nil
      same
    case Walk.Past{Walk.Cur{_, _, _}, False{}}:
      nil

# the reading once the quote was there
def opened_at(
  +tree: Held.Tree,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +more: List<&2, Parse.Frame>,
  +pairs: V.Json,
  -words: Array<U32>,
  +l: Nat,
  +a: U32,
  ok: Bool,
  okay: {ok == True{} : Bool},
  got: Opening(tree, first, left, at, more, pairs, Walk.Past{Walk.Cur{words, l, a}, ok})
) -> {R.over(M.between_members(first, pairs, more), R.view(tree, left, at))
  == R.over(T.opened(M.key_top(M.base(first, pairs)), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}:
  match ok:
    case True{}:
      (_, eq) = got
      eq
    case False{}:
      Empty.absurd({R.over(M.between_members(first, pairs, more), R.view(tree, left, at))
          == R.over(T.opened(M.key_top(M.base(first, pairs)), more), R.view(tree, l, a)) : Maybe<&2, V.Json>},
        Bools.impossible(okay))

# the words a member put leaves
def put_words(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +slots: Walk.Slots(shape),
  past: Walk.Past,
  out: Walk.Out<Walk.Slots(shape)>,
  done: F.Claim(tree, Walk.Put{shape, slots, past}, out)
) -> F.Words(tree, F.out.words(Walk.Slots(shape), out)):
  match past:
    case Walk.Past{Walk.Cur{_, +l, +a}, +ok}:
      F.words_of(Walk.Slots(shape), tree, out, v => l2 => a2 =>
        {ok == True{} : Bool} & F.PutSpec(tree, shape, slots, l, a, v, l2, a2), done)

# what was made of the member
def picked_after(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  -words: Array<U32>,
  +lq: Nat,
  +aq: U32,
  +ok: Bool,
  opening: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->  # noqa: S003 a premise over one line
    Opening(tree, first, left, at, more, pairs, Walk.Past{Walk.Cur{words, lq, aq}, ok}),
  stops: {ok == True{} : Bool} -> {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  put_out: Walk.Out<Walk.Slots(shape)>,
  put: F.Done(Walk.Slots(shape), tree, put_out, v => l => a => {ok == True{} : Bool} &
    F.PutSpec(tree, shape, slots, lq, aq, v, l, a)),
  out: Walk.Out<S.Of(shape)>,
  done: F.Claim(tree, Walk.Picked{shape, skips, first, slots, left, at, put_out}, out)
) -> F.Done(S.Of(shape), tree, out, v => l => a => F.PickSpec(tree, shape, skips, first, slots, left, at, v, l, a)):
  match put_out:
    case Walk.Out{Walk.Cur{put_words, +l1, +a1}, None{}}:
      done
    case Walk.Out{Walk.Cur{put_words, +l1, +a1}, Some{+filled}}:
      (_, p) = put
      (+okay, placed) = p
      F.done_map(S.Of(shape), tree, out,
        v => l => a => F.PickSpec(tree, shape, skips, False{}, filled, l1, a1, v, l, a),
        v => l => a => F.PickSpec(tree, shape, skips, first, slots, left, at, v, l, a),
        v => l => a => rest => pick_member(tree, shape, skips, first, slots, filled, left, at, lq, aq, l1, a1, v, l, a,
          more => pairs => opened_at(tree, first, left, at, more, pairs, words, lq, aq, ok, okay, opening(more, pairs)),
          e => stops(okay, e), placed, rest),
        done)

# a member from its start, by whether its quote was there and a field took it
def pick_more(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  past: Walk.Past,
  opening: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json -> Opening(tree, first, left, at, more, pairs, past),
  stops: {M.passed_it(past) == True{} : Bool} -> {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  put_out: Walk.Out<Walk.Slots(shape)>,
  put: F.Claim(tree, Walk.Put{shape, slots, past}, put_out),
  out: Walk.Out<S.Of(shape)>,
  done: F.Claim(tree, Walk.Picked{shape, skips, first, slots, left, at, put_out}, out)
) -> F.Done(S.Of(shape), tree, out, v => l => a => F.PickSpec(tree, shape, skips, first, slots, left, at, v, l, a)):
  match past:
    case Walk.Past{Walk.Cur{words, +lq, +aq}, +ok}:
      picked_after(tree, shape, skips, first, slots, left, at, words, lq, aq, ok,
        more => pairs => opening(more, pairs), e => later => stops(e, later), put_out, put, out, done)

# the same, at the end of a walk that went on
def passed_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  -words: Array<U32>,
  +ok: Bool,
  spec: {ok == True{} : Bool} & F.PickSpec(tree, shape, skips, False{}, slots, l1, a1, value, l, a),
  took: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->  # noqa: S003 a premise over one line
    M.Skipped(tree, left, at, Declared.names(shape), M.between_members(first, pairs, more), M.base(first, pairs), more,
    Walk.Skipped{Walk.Cur{words, l1, a1}, ok}),
  stops: {ok == True{} : Bool} -> {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  may: {ok == True{} : Bool} -> {skips == True{} : Bool}
) -> F.PickSpec(tree, shape, skips, first, slots, left, at, value, l, a):
  match ok:
    case True{}:
      (_, rest) = spec
      pick_skipped(tree, shape, skips, first, slots, left, at, l1, a1, value, l, a, may({==}),
        more => pairs => F.took_of(tree, left, at, Declared.names(shape), M.between_members(first, pairs, more),
          M.base(first, pairs), more, words, l1, a1, took(more, pairs)),
        e => stops({==}, e), rest)
    case False{}:
      (no, _) = spec
      Empty.absurd(F.PickSpec(tree, shape, skips, first, slots, left, at, value, l, a), Bools.impossible(no))

# a member no field took, by whether it was skipped
def passed_join(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  skipped: Walk.Skipped,
  took: @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->  # noqa: S003 a premise over one line
    M.Skipped(tree, left, at, Declared.names(shape), M.between_members(first, pairs, more), M.base(first, pairs), more,
    skipped),
  stops: {M.went(skipped) == True{} : Bool} -> {first == False{} : Bool} -> W.Stops(R.view(tree, left, at)),
  may: {M.went(skipped) == True{} : Bool} -> {skips == True{} : Bool},
  out: Walk.Out<S.Of(shape)>,
  done: F.Claim(tree, Walk.Passed{shape, skips, slots, skipped}, out)
) -> F.Done(S.Of(shape), tree, out, v => l => a => F.PickSpec(tree, shape, skips, first, slots, left, at, v, l, a)):
  match skipped:
    case Walk.Skipped{Walk.Cur{words, +l1, +a1}, +ok}:
      F.done_map(S.Of(shape), tree, out,
        v => l => a => {ok == True{} : Bool} & F.PickSpec(tree, shape, skips, False{}, slots, l1, a1, v, l, a),
        v => l => a => F.PickSpec(tree, shape, skips, first, slots, left, at, v, l, a),
        v => l => a => spec => passed_at(tree, shape, skips, first, slots, left, at, l1, a1, v, l, a, words, ok, spec,
          more => pairs => took(more, pairs), e => later => stops(e, later), e => may(e)),
        done)

# what was read in order is what is given back
def again_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +left: Nat,
  +at: U32,
  +l1: Nat,
  +a1: U32,
  +x: S.Of(shape),
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  there: {value == x : S.Of(shape)} & {l == l1 : Nat} & {a == a1 : U32},
  spec: F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, x, l1, a1)
) -> F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, value, l, a):
  (ev, p) = there
  (el, ea) = p
  %Equal.sym(S.Of(shape), value, x, ev) : F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, _, l, a)
  %Equal.sym(Nat, l, l1, el) : F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, x, _, a)
  %Equal.sym(U32, a, a1, ea) : F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, x, l1, _)
  spec

# the fields read in their order, or else in any
def again_join(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +left: Nat,
  +at: U32,
  read: Walk.Out<S.Of(shape)>,
  fields: F.Fielded(tree, shape, shape, skips, True{}, left, at, read),
  out: Walk.Out<S.Of(shape)>,
  done: F.Claim(tree, Walk.Again{shape, skips, left, at, read}, out)
) -> F.Fielded(tree, shape, shape, skips, True{}, left, at, out):
  match read:
    case Walk.Out{Walk.Cur{words, +l1, +a1}, None{}}:
      done
    case Walk.Out{Walk.Cur{words, +l1, +a1}, Some{+x}}:
      (_, spec) = fields
      F.done_map(S.Of(shape), tree, out,
        v => l => a => {v == x : S.Of(shape)} & {l == l1 : Nat} & {a == a1 : U32},
        v => l => a => F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, v, l, a),
        v => l => a => there => again_at(tree, shape, skips, left, at, l1, a1, x, v, l, a, there, spec),
        done)

# --- what the modes called need ---

# the words a token leaves are the tree's
def token_words(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  -top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +want: U32,
  past: Walk.Past,
  tokened: R.Tokened(tree, left, at, top, more, want, past)
) -> {cur_words(past_cur(past)) == Held.held(tree) : Array<U32>}:
  match past:
    case Walk.Past{Walk.Cur{_, _, _}, True{}}:
      (same, _) = tokened
      same
    case Walk.Past{Walk.Cur{_, _, _}, False{}}:
      (same, _) = tokened
      same

# the mode that follows a first reading needs what that reading needed
def again_pre(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Of(shape)>,
  words: F.Words(tree, F.out.words(S.Of(shape), out)),
  proper: F.Proper(shape),
  record: F.Record(shape)
) -> F.Pre(tree, Walk.Again{shape, skips, left, at, out}):
  match out:
    case Walk.Out{Walk.Cur{_, _, _}, _}:
      (words, (proper, record))

# reading in any order needs the tree's words where the last token left them
def pick_pre(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  past: Walk.Past,
  words: {cur_words(past_cur(past)) == Held.held(tree) : Array<U32>},
  proper: F.Proper(shape),
  record: F.Record(shape)
) -> F.Pre(tree, Walk.Pick{shape, skips, first, slots, past}):
  match past:
    case Walk.Past{Walk.Cur{_, _, _}, _}:
      (words, (proper, record))

# a member can be put in a field from the tree's words and a proper shape
def put_pre(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +slots: Walk.Slots(shape),
  past: Walk.Past,
  words: {cur_words(past_cur(past)) == Held.held(tree) : Array<U32>},
  proper: F.Proper(shape)
) -> F.Pre(tree, Walk.Put{shape, slots, past}):
  match past:
    case Walk.Past{Walk.Cur{_, _, _}, _}:
      (words, proper)

# after a member was put, the words are still the tree's
def picked_pre(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  out: Walk.Out<Walk.Slots(shape)>,
  words: F.Words(tree, F.out.words(Walk.Slots(shape), out)),
  proper: F.Proper(shape),
  record: F.Record(shape)
) -> F.Pre(tree, Walk.Picked{shape, skips, first, slots, left, at, out}):
  match out:
    case Walk.Out{Walk.Cur{_, _, _}, _}:
      (words, (proper, record))

# a skipped member leaves the words as they were
def passed_pre(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  skipped: Walk.Skipped,
  nil: F.Skip(tree, shape, first, left, at, [], V.JNil{}, skipped),
  proper: F.Proper(shape),
  record: F.Record(shape)
) -> F.Pre(tree, Walk.Passed{shape, skips, slots, skipped}):
  match skipped:
    case Walk.Skipped{Walk.Cur{_, _, _}, _}:
      (same, _) = nil
      (same, (proper, record))

# where a name was tried
def try_cur(try: Walk.Try) -> Walk.Cur:  # noqa: L001 only proofs read it
  match try:
    case Walk.Try{st, _}:
      st

# the words a name tried leaves
def try_words(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +name: String,
  -rd0: Read.Read,
  +pairs: V.Json,
  +more: List<&2, Parse.Frame>,
  try: Walk.Try,
  tried: M.Tried(tree, left, at, name, rd0, pairs, more, try)
) -> {cur_words(try_cur(try)) == Held.held(tree) : Array<U32>}:
  match try:
    case Walk.Try{Walk.Cur{_, _, _}, _}:
      (same, _) = tried
      same

# a field whose name was tried needs the words that try left
def hit_pre(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +others: Walk.Slots(rest),
  try: Walk.Try,
  words: {cur_words(try_cur(try)) == Held.held(tree) : Array<U32>},
  proper_of: F.Proper(of),
  proper_rest: F.Proper(rest)
) -> F.Pre(tree, Walk.Hit{presence, of, rest, others, try}):
  match try:
    case Walk.Try{Walk.Cur{_, _, _}, _}:
      (words, (proper_of, proper_rest))

# --- the steps the induction takes ---

# a walk that came to a `}` with no member left
def pick_done(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  -words: Array<U32>,
  same: {words == Held.held(tree) : Array<U32>},
  got: Maybe<&2, S.Of(shape)>,
  +e: {Walk.finish(shape, slots) == got : Maybe<&2, S.Of(shape)>}
) -> F.Done(S.Of(shape), tree, Walk.Out{Walk.Cur{words, left, at}, got},
  v => l => a => F.PickPast(tree, True{}, shape, skips, first, slots, left, at, v, l, a)):
  match got:
    case None{}:
      (same, Unit{})
    case Some{+v}:
      (same, ({==}, ({==}, P.picked_finish(shape, slots, shape, v, e))))

# the members left, from before the blanks and the comma or `}`
def pick_on(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +first: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Of(shape)>,
  done: F.Claim(tree, Walk.Pick{shape, skips, first, slots, Walk.token(Walk.Cur{Held.held(tree), left, at}, 4)}, out)
) -> F.Done(S.Of(shape), tree, out, v => l => a => F.PickSpec(tree, shape, skips, first, slots, left, at, v, l, a)):
  pick_past(tree, shape, skips, first, slots, left, at, Walk.token(Walk.Cur{Held.held(tree), left, at}, 4),
    more => pairs => R.token_ok(tree, left, at, M.obj_top(first, pairs), more, 4, {==}),
    e => M.token_stops(tree, left, at, 4, {==}, e), F.back_token(tree, left, at, 4), out, done)

# a record read again from its `{`
def anew_done(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Of(shape)>,
  done: F.Done(S.Of(shape), tree, out, v => l => a => F.PickSpec(tree, shape, skips, True{},  # noqa: S003
    Walk.unread(shape), left,
    at, v, l, a))
) -> F.Done(S.Of(shape), tree, out, v => l => a => {True{} == True{} : Bool} &
  F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, v, l, a)):
  F.done_map(S.Of(shape), tree, out,
    v => l => a => F.PickSpec(tree, shape, skips, True{}, Walk.unread(shape), left, at, v, l, a),
    v => l => a => {True{} == True{} : Bool} & F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, v, l, a),
    v => l => a => spec => ({==}, pick_fields(tree, shape, skips, left, at, v, l, a, spec)), done)

# --- the look back before a second reading ---

# the words stay the tree's through the scan
def flat_words(
  +tree: Held.Tree,
  fuel: Nat,
  +at: U32,
  state: Walk.Nest
) -> {cur_words(past_cur(Walk.flat.go(fuel, Octets.peek(Held.held(tree), at), at, state)))
  == Held.held(tree) : Array<U32>}:
  match fuel:
    case 0n:
      %Held.peek_same(tree, at) :
        {cur_words(past_cur(Walk.flat.go(0n, _, at, state))) == Held.held(tree) : Array<U32>}
      {==}
    case 1n+more:
      %Held.peek_same(tree, at) :
        {cur_words(past_cur(Walk.flat.go(1n+more, _, at, state))) == Held.held(tree) : Array<U32>}
      flat_words(tree, more, U32.add(at, 1), Walk.nest(state, Held.octet(tree, at)))

# that a place is the one asked about, whatever the answer beside it
def Back(+tree: Held.Tree, +left: Nat, +at: U32, past: Walk.Past) -> Type:  # noqa: L001 only proofs read it
  match past:
    case Walk.Past{Walk.Cur{words, l, a}, _}:
      {words == Held.held(tree) : Array<U32>} & {l == left : Nat} & {a == at : U32}

# the scan's answer is given at the place it was asked at
def back_of(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  scanned: Walk.Past,
  words: {cur_words(past_cur(scanned)) == Held.held(tree) : Array<U32>}
) -> Back(tree, left, at, Walk.flat.back(scanned, left, at)):
  match scanned:
    case Walk.Past{Walk.Cur{_, _, _}, _}:
      (words, ({==}, {==}))

# whether a record is read again is told at its `{`
def again_back(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  strayed: Bool,
  +end: Nat,
  +left: Nat,
  +at: U32
) -> Back(tree, left, at, Walk.again.on(strayed, end, Held.held(tree), left, at)):
  match strayed:
    case True{}:
      back_of(tree, left, at, Walk.flat.go(Nat.sub(left, end), Octets.peek(Held.held(tree), at), at, Walk.Flat{}),
        flat_words(tree, Nat.sub(left, end), at, Walk.Flat{}))
    case False{}:
      ({==}, ({==}, {==}))

# anew pre
def anew_pre(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +left: Nat,
  +at: U32,
  past: Walk.Past,
  back: Back(tree, left, at, past),
  proper: F.Proper(shape),
  record: F.Record(shape)
) -> F.Pre(tree, Walk.Anew{shape, skips, past}):
  match past:
    case Walk.Past{Walk.Cur{_, _, _}, _}:
      (words, _) = back
      (words, (proper, record))

# the same, once the place is known to be that one
def moved(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +ok: Bool,
  +l1: Nat,
  +a1: U32,
  +left: Nat,
  +at: U32,
  +value: S.Of(shape),
  +l: Nat,
  +a: U32,
  el: {l1 == left : Nat},
  ea: {a1 == at : U32},
  spec: {ok == True{} : Bool} & F.FieldsSpec(tree, shape, shape, skips, True{}, l1, a1, value, l, a)
) -> F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, value, l, a):
  (_, fields) = spec
  %el : F.FieldsSpec(tree, shape, shape, skips, True{}, _, at, value, l, a)
  %ea : F.FieldsSpec(tree, shape, shape, skips, True{}, l1, _, value, l, a)
  fields

# what was read again is what reading it says, from the `{` it was asked at
def again_none(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +left: Nat,
  +at: U32,
  past: Walk.Past,
  back: Back(tree, left, at, past),
  out: Walk.Out<S.Of(shape)>,
  done: F.Claim(tree, Walk.Anew{shape, skips, past}, out)
) -> F.Done(S.Of(shape), tree, out, v => l => a => F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, v, l, a)):
  match past:
    case Walk.Past{Walk.Cur{_, +l1, +a1}, +ok}:
      (_, place) = back
      (el, ea) = place
      F.done_map(S.Of(shape), tree, out,
        v => l => a => {ok == True{} : Bool} & F.FieldsSpec(tree, shape, shape, skips, True{}, l1, a1, v, l, a),
        v => l => a => F.FieldsSpec(tree, shape, shape, skips, True{}, left, at, v, l, a),
        v => l => a => spec => moved(tree, shape, skips, ok, l1, a1, left, at, v, l, a, el, ea, spec),
        done)

# the members after a member that was skipped
def passed_on(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +slots: Walk.Slots(shape),
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Of(shape)>,
  done: F.Done(S.Of(shape), tree, out, v => l => a => F.PickSpec(tree, shape, skips, False{}, slots, left, at, v, l, a))
) -> F.Done(S.Of(shape), tree, out, v => l => a => {True{} == True{} : Bool} &
  F.PickSpec(tree, shape, skips, False{}, slots, left, at, v, l, a)):
  F.done_map(S.Of(shape), tree, out,
    v => l => a => F.PickSpec(tree, shape, skips, False{}, slots, left, at, v, l, a),
    v => l => a => {True{} == True{} : Bool} & F.PickSpec(tree, shape, skips, False{}, slots, left, at, v, l, a),
    _v => _l => _a => spec => ({==}, spec), done)

# a needed field's value, whatever name its member has
def value_needed(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Of(of)>,
  done: F.Done(S.Of(of), tree, out, v => l => a => @+pl: Fr.Place -> @+more: List<&2,  # noqa: S003
    Parse.Frame> -> F.ValSpec(tree, pl, more, of, left, at, v, l, a))
) -> F.Done(S.Of(of), tree, out, v => l => a => @+name: String -> @+more: List<&2,
  Parse.Frame> -> @+pairs: V.Json -> F.Slot(tree, name, S.Needed{}, of, left, at, v, l, a, more, pairs)):
  F.done_map(S.Of(of), tree, out,
    v => l => a => @+pl: Fr.Place -> @+more: List<&2, Parse.Frame> -> F.ValSpec(tree, pl, more, of, left, at, v, l, a),
    v => l => a => @+name: String -> @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->
      F.Slot(tree, name, S.Needed{}, of, left, at, v, l, a, more, pairs),
    v => l => a => spec => name => more => pairs => F.slot_needed(tree, name, of, left, at, v, l, a, more, pairs,
      spec(Fr.Member{pairs, name}, more)),
    done)

# the value of a field with a default
def value_or(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +value: V.Json,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Of(of)>,
  done: F.Done(S.Of(of), tree, out, v => l => a => @+pl: Fr.Place -> @+more: List<&2,  # noqa: S003
    Parse.Frame> -> F.ValSpec(tree, pl, more, of, left, at, v, l, a))
) -> F.Done(S.Of(of), tree, out, v => l => a => @+name: String -> @+more: List<&2,
  Parse.Frame> -> @+pairs: V.Json -> F.Slot(tree, name, S.Or{value}, of, left, at, v, l, a, more, pairs)):
  F.done_map(S.Of(of), tree, out,
    v => l => a => @+pl: Fr.Place -> @+more: List<&2, Parse.Frame> -> F.ValSpec(tree, pl, more, of, left, at, v, l, a),
    v => l => a => @+name: String -> @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->
      F.Slot(tree, name, S.Or{value}, of, left, at, v, l, a, more, pairs),
    v => l => a => spec => name => more => pairs => F.slot_or(tree, name, value, of, left, at, v, l, a, more, pairs,
      spec(Fr.Member{pairs, name}, more)),
    done)

# the value of a field that may be left out
def value_omittable(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Of(of)>,
  done: F.Done(S.Of(of), tree, out, v => l => a => @+pl: Fr.Place -> @+more: List<&2,  # noqa: S003
    Parse.Frame> -> F.ValSpec(tree, pl, more, of, left, at, v, l, a))
) -> F.Done(Maybe<&2, S.Of(of)>, tree, Walk.just(S.Of(of), out), v => l => a => @+name: String -> @+more: List<&2,
  Parse.Frame> -> @+pairs: V.Json -> F.Slot(tree, name, S.Omittable{}, of, left, at, v, l, a, more, pairs)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      done
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+v}}:
      (same, spec) = done
      (same, name => more => pairs => F.slot_omittable(tree, name, of, left, at, v, l, a, more, pairs,
        spec(Fr.Member{pairs, name}, more)))

# the value of a field that may be missing
def value_optional(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  out: Walk.Out<Maybe<&2, S.Of(of)>>,
  done: F.Done(Maybe<&2, S.Of(of)>, tree, out, v => l => a => @+pl: Fr.Place -> @+more: List<&2,  # noqa: S003
    Parse.Frame> -> F.ValSpec(tree, pl, more, S.Opt{of}, left, at, v, l, a))
) -> F.Done(Maybe<&2, S.Of(of)>, tree, F.cleared.out(of, out), v => l => a => @+name: String -> @+more: List<&2,
  Parse.Frame> -> @+pairs: V.Json -> F.Slot(tree, name, S.Optional{}, of, left, at, v, l, a, more, pairs)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      done
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+v}}:
      (same, spec) = done
      (same, name => more => pairs => F.slot_optional(tree, name, of, left, at, v, l, a, more, pairs,
        spec(Fr.Member{pairs, name}, more)))
