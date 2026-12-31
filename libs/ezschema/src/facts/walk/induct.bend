# The induction over the walk: what each mode says, from what the modes it
# calls say.
import Base
import ezjson@1.15.0.0/src/parse.bend as Parse
import ezjson@1.15.0.0/src/read.bend as Read
import ezjson@1.15.0.0/src/value.bend as V
import ezjson@1.15.0.0/src/facts/octets/held.bend as Held
import ../../declared.bend as Declared
import ../../quick.bend as Quick
import ../../shape.bend as S
import ../../walk.bend as Walk
import ../../facts/bools.bend as Bools
import ./reader.bend as R
import ./frame.bend as F
import ./anyorder.bend as A
import ./texts.bend as T
import ./slots.bend as P
import ./shapes.bend as Sh
import ./members.bend as Mem
import ./follow.bend as M
import ./words.bend as W

# --- what the modes called need ---

# a record's members can be walked once its `{` was passed
def record_pre(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  proper: M.Proper(shape),
  record: M.Record(shape),
  +skips: Bool,
  +left: Nat,
  +at: U32,
  past: Walk.Past,
  nil: R.Tokened(tree, left, at, Read.Start{}, [], 3, past)
) -> M.Pre(tree, Walk.Record{shape, past, skips}):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (same, _) = nil
      (same, (proper, record))
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, _) = nil
      (same, (proper, record))

# a comma looked for leaves the tree's words
def comma_pre(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +acc: List<&2, S.Of(of)>,
  proper: M.Proper(of),
  +left: Nat,
  +at: U32,
  past: Walk.Past,
  nil: R.Tokened(tree, left, at, Read.Start{}, [], 6, past)
) -> M.Pre(tree, Walk.Comma{of, past, acc}):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (same, _) = nil
      (same, proper)
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, _) = nil
      (same, proper)

# so does a `}` looked for
def shut_pre(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  past: Walk.Past,
  nil: R.Tokened(tree, left, at, Read.Start{}, [], 4, past)
) -> M.Pre(tree, Walk.Shut{record, skips, first, past}):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (same, _) = nil
      same
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, _) = nil
      same

# and a `[` with the `]` that may follow it
def open_pre(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  proper: M.Proper(of),
  +left: Nat,
  +at: U32,
  arr: Walk.Arr,
  opened: M.Opened(tree, left, at, arr)
) -> M.Pre(tree, Walk.Open{of, arr}):
  match arr:
    case Walk.Arr{Walk.Cur{words, +l, +a}, +open, +empty}:
      (same, _) = opened
      (same, proper)

# an item read leaves the words the next comma is looked for in
def after_pre(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +acc: List<&2, S.Of(of)>,
  proper: M.Proper(of),
  before: Walk.Out<S.Of(of)>,
  -spec: S.Of(of) -> Nat -> U32 -> Type,
  done: M.Done(S.Of(of), tree, before, spec)
) -> M.Pre(tree, Walk.After{of, before, acc}):
  match before:
    case Walk.Out{Walk.Cur{words, +l, +a}, got}:
      (same, _) = done
      (same, proper)

# a field's value read leaves what the fields after it need
def then_pre(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  before: Walk.Out<S.Held(presence, S.Of(of))>,
  -spec: S.Held(presence, S.Of(of)) -> Nat -> U32 -> Type,
  done: M.Done(S.Held(presence, S.Of(of)), tree, before, spec),
  proper: M.Proper(rest),
  record_is: M.Record(rest),
  within: M.Within(rest, record)
) -> M.Pre(tree, Walk.Then{presence, of, rest, record, skips, first, before}):
  match before:
    case Walk.Out{Walk.Cur{words, +l, +a}, got}:
      (same, _) = done
      (same, (proper, (record_is, within)))

# the other fields' names are among the record's too
def within_rest(  # noqa: L001 only proofs read it
  +name: String,
  +rest: S.Shape,
  +record: S.Shape,
  within: {Sh.within(name <> Declared.names(rest), Declared.names(record)) == True{} : Bool}
) -> M.Within(rest, record):
  Bools.right(Declared.has(name, Declared.names(record)),
    Sh.within(Declared.names(rest), Declared.names(record)), within)

# the octet seen says whether a `null` can stand there
def null_pre(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  proper: M.Proper(of),
  +left: Nat,
  +at: U32,
  seen: Walk.Seen,
  blanked: R.Blanked(tree, left, at, Read.Start{}, [], seen),
  rested: Mem.Rested(tree, left, at, seen)
) -> M.Pre(tree, Walk.Null{of, Walk.perhaps(seen)}):
  match seen:
    case Walk.Seen{words, +l, +a, +octet}:
      (same, p) = blanked
      (here, _) = p
      (no, _) = rested
      (same, (proper, (no,
        %here : {U32.is_eq(_, 110) == U32.is_eq(octet, 110) : Bool}
        {==})))

# a value that may be, where no blank stands before it
def opt_here(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  +l: Nat,
  +a: U32,
  -words: Array<U32>,
  +octet: U32,
  first: R.Blanked(tree, left, at, Read.Start{}, [], Walk.Seen{words, l, a, octet}),
  blanked: @+top: Read.Top -> @+more: List<&2, Parse.Frame> ->  # noqa: S003 a premise over one line
    R.Blanked(tree, left, at, top, more, Walk.Seen{words, l, a, octet}),
  turned: @n: {U32.is_eq(octet, 110) == True{} : Bool} ->{Bool.or(Walk.blank(Read.kind(R.seen.at(tree, left, at))),
    U32.is_eq(R.seen.at(tree, left, at), 110)) == True{} : Bool},
  out: Walk.Out<Maybe<&2, S.Of(of)>>,
  done: M.Claim(tree, Walk.Null{of, Walk.Perhaps{Walk.Cur{words, l, a}, U32.is_eq(octet, 110)}}, out)
) -> M.Opted(tree, of, left, at, out):
  (_, p) = first
  (+here, _) = p
  M.opt_done(tree, of, left, at, l, a, U32.is_eq(octet, 110), words, octet,
    %here : {U32.is_eq(_, 110) == U32.is_eq(octet, 110) : Bool}
    {==},
    n => turned(%Equal.sym(U32, octet, R.seen.at(tree, l, a), here) : {U32.is_eq(_, 110) == True{} : Bool}
      n),
    blanked, out, done)

# and where the blanks were passed first
def opt_seen(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +of: S.Shape,
  +left: Nat,
  +at: U32,
  seen: Walk.Seen,
  first: R.Blanked(tree, left, at, Read.Start{}, [], seen),
  blanked: @+top: Read.Top -> @+more: List<&2, Parse.Frame> -> R.Blanked(tree, left, at, top, more, seen),
  rested: Mem.Rested(tree, left, at, seen),
  out: Walk.Out<Maybe<&2, S.Of(of)>>,
  done: M.Claim(tree, Walk.Null{of, Walk.perhaps(seen)}, out)
) -> M.Opted(tree, of, left, at, out):
  match seen:
    case Walk.Seen{words, +l, +a, +octet}:
      (_, turned) = rested
      opt_here(tree, of, left, at, l, a, words, octet, first, blanked, turned, out, done)

# the fields' claim is the claim of the record whose `{` was passed
def record_opened(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +skips: Bool,
  +left: Nat,
  +at: U32,
  out: Walk.Out<S.Of(shape)>,
  done: M.Fielded(tree, shape, shape, skips, True{}, left, at, out)
) -> M.Done(S.Of(shape), tree, out, v => l => a => {True{} == True{} : Bool} &
  M.FieldsSpec(tree, shape, shape, skips, True{}, left, at, v, l, a)):
  M.done_map(S.Of(shape), tree, out, v => l => a => M.FieldsSpec(tree, shape, shape, skips, True{}, left, at, v, l, a),
    v => l => a => {True{} == True{} : Bool} & M.FieldsSpec(tree, shape, shape, skips, True{}, left, at, v, l, a),
    _v => _l => _a => spec => ({==}, spec), done)

# a `}` after skipped members closes the record
def shutting_yes(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +record: S.Shape,
  +skips: Bool,
  +left: Nat,
  +at: U32,
  out: Walk.Out<Unit>,
  done: M.Fielded(tree, S.End{}, record, skips, False{}, left, at, out)
) -> M.Done(Unit, tree, out, v => l => a => {True{} == True{} : Bool} &
  M.FieldsSpec(tree, S.End{}, record, skips, False{}, left, at, v, l, a)):
  M.done_map(Unit, tree, out, v => l => a => M.FieldsSpec(tree, S.End{}, record, skips, False{}, left, at, v, l, a),
    v => l => a => {True{} == True{} : Bool} & M.FieldsSpec(tree, S.End{}, record, skips, False{}, left, at, v, l, a),
    _v => _l => _a => spec => ({==}, spec), done)

# a record mode whose shape is none is not met
def no_record(-A: Type, no: {False{} == True{} : Bool}) -> A:  # noqa: L001 only proofs read it
  Empty.absurd(A, Bools.impossible(no))

# what the walk's try is, said as the claim on it
def tried_claim(  # noqa: L001,S009 only proofs read it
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
  out: Walk.Out<M.Pairs(presence, of, rest)>,
  claim: M.Claim(tree, Walk.Field{name, says, presence, of, rest, record, skips, first, try}, out)
) -> M.TryDone(tree, name, says, presence, of, rest, record, skips, first, try, out):
  match try:
    case Walk.Try{Walk.Cur{words, +l, +a}, +hit}:
      claim

# a field's name tried leaves what reading the field needs
def field_pre(  # noqa: L001,S009 only proofs read it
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
  proper: M.Proper(S.Row{name, says, presence, of, rest}),
  within: M.Within(S.Row{name, says, presence, of, rest}, record),
  try: Walk.Try,
  nil: M.Trying(tree, name, first, left, at, [], V.JNil{}, try)
) -> M.Pre(tree, Walk.Field{name, says, presence, of, rest, record, skips, first, try}):
  match try:
    case Walk.Try{Walk.Cur{words, +l, +a}, +hit}:
      (same, _) = nil
      (same, (proper, within))

# the claim after a skipped member, by whether it was skipped
def miss_claim(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  skipped: Walk.Skipped,
  out: Walk.Out<M.Pairs(presence, of, rest)>,
  claim: M.Claim(tree, Walk.Miss{name, says, presence, of, rest, record, skips, first, skipped}, out)
) -> M.SkippedDone(tree, S.Row{name, says, presence, of, rest}, record, skips, first, skipped, out):
  match skipped:
    case Walk.Skipped{Walk.Cur{words, +l, +a}, +ok}:
      claim

# a skipped member leaves what the same fields need
def miss_pre(  # noqa: L001,S009 only proofs read it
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
  proper: M.Proper(S.Row{name, says, presence, of, rest}),
  within: M.Within(S.Row{name, says, presence, of, rest}, record),
  skipped: Walk.Skipped,
  nil: M.Skip(tree, record, first, left, at, [], V.JNil{}, skipped)
) -> M.Pre(tree, Walk.Miss{name, says, presence, of, rest, record, skips, first, skipped}):
  match skipped:
    case Walk.Skipped{Walk.Cur{words, +l, +a}, +ok}:
      (same, _) = nil
      (same, (proper, within))

# what was said past the last members is said of the fields' end
def shut_spec(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +record: S.Shape,
  +skips: Bool,
  +left: Nat,
  +at: U32,
  +value: Unit,
  +l: Nat,
  +a: U32,
  spec: {True{} == True{} : Bool} & M.FieldsSpec(tree, S.End{}, record, skips, False{}, left, at, value, l, a)
) -> M.FieldsSpec(tree, S.End{}, record, skips, False{}, left, at, value, l, a):
  (_, fields) = spec
  fields

# a member that was not skipped leaves nothing to say
def shut_no(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  +value: Unit,
  +l: Nat,
  +a: U32,
  spec: {False{} == True{} : Bool} & M.FieldsSpec(tree, S.End{}, record, skips, False{}, left, at, value, l, a)
) -> M.FieldsSpec(tree, S.End{}, record, skips, first, left, at, value, l, a):
  (no, _) = spec
  Empty.absurd(M.FieldsSpec(tree, S.End{}, record, skips, first, left, at, value, l, a), Bools.impossible(no))

# the claim at the `}`, by whether one more member was skipped
def shut_claim(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  skipped: Walk.Skipped,
  out: Walk.Out<Unit>,
  claim: M.Claim(tree, Walk.Shutting{record, skips, skipped}, out)
) -> M.SkippedDone(tree, S.End{}, record, skips, first, skipped, out):
  match skipped:
    case Walk.Skipped{Walk.Cur{words, +l, +a}, True{}}:
      M.done_map(Unit, tree, out,
        v => l2 => a2 => {True{} == True{} : Bool} & M.FieldsSpec(tree, S.End{}, record, skips, False{}, l, a, v, l2,
          a2),
        v => l2 => a2 => M.FieldsSpec(tree, S.End{}, record, skips, False{}, l, a, v, l2, a2),
        v => l2 => a2 => spec => shut_spec(tree, record, skips, l, a, v, l2, a2, spec), claim)
    case Walk.Skipped{Walk.Cur{words, +l, +a}, False{}}:
      M.done_map(Unit, tree, out,
        v => l2 => a2 => {False{} == True{} : Bool} & M.FieldsSpec(tree, S.End{}, record, skips, False{}, l, a, v, l2,
          a2),
        v => l2 => a2 => M.FieldsSpec(tree, S.End{}, record, skips, first, l, a, v, l2, a2),
        v => l2 => a2 => spec => shut_no(tree, record, skips, first, l, a, v, l2, a2, spec), claim)

# a skipped member leaves what looking for the `}` needs
def shutting_pre(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +record: S.Shape,
  +skips: Bool,
  +first: Bool,
  +left: Nat,
  +at: U32,
  skipped: Walk.Skipped,
  nil: M.Skip(tree, record, first, left, at, [], V.JNil{}, skipped)
) -> M.Pre(tree, Walk.Shutting{record, skips, skipped}):
  match skipped:
    case Walk.Skipped{Walk.Cur{words, +l, +a}, +ok}:
      (same, _) = nil
      same

# a member skipped past the first had its comma
def skip_stops(  # noqa: L001 only proofs read it
  skips: Bool,
  +record: S.Shape,
  first: Bool,
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  went: {Mem.went(Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})) == True{} : Bool},
  later: {first == False{} : Bool}
) -> W.Stops(R.view(tree, left, at)):
  match skips first:
    case False{} _:
      Empty.absurd(W.Stops(R.view(tree, left, at)), Bools.impossible(went))
    case True{} True{}:
      Empty.absurd(W.Stops(R.view(tree, left, at)), Bools.impossible(Equal.sym(Bool, True{}, False{}, later)))
    case True{} False{}:
      Mem.token_stops(tree, left, at, 6, {==},
        Mem.skip_comma_passed(Walk.token(Walk.Cur{Held.held(tree), left, at}, 6), Declared.names(record), left, at,
          went))

# a null that was passed, cleared at once or after being read as one
def opted_null(
  +of: S.Shape,
  past: Walk.Past
) -> {Walk.cleared.null(of, past) == M.cleared.out(of, Walk.null(S.Of(of), past)) : Walk.Out<Maybe<&2, S.Of(of)>>}:
  match past:
    case Walk.Past{_, True{}}:
      {==}
    case Walk.Past{_, False{}}:
      {==}

# a value that is there is not cleared
def opted_value(
  +of: S.Shape,
  out: Walk.Out<S.Of(of)>
) -> {Walk.just(S.Of(of), out) == M.cleared.out(of, Walk.just(S.Of(of), out)) : Walk.Out<Maybe<&2, S.Of(of)>>}:
  match out:
    case Walk.Out{_, None{}}:
      {==}
    case Walk.Out{_, Some{_}}:
      {==}

# an optional field's value is what reading it as one that may be null, and
# clearing that, gives
def opted_same(
  fuel: Nat,
  +of: S.Shape,
  perhaps: Walk.Perhaps
) -> {Walk.walk(fuel, Walk.Opted{of, perhaps}) == M.cleared.out(of, Walk.walk(fuel, Walk.Null{of, perhaps}))
    : Walk.Out<Maybe<&2, S.Of(of)>>}:
  match fuel perhaps:
    case 0n Walk.Perhaps{Walk.Cur{_, _, _}, _}:
      {==}
    case 1n+_ Walk.Perhaps{st, True{}}:
      opted_null(of, Walk.lit("null", st))
    case 1n++f Walk.Perhaps{st, False{}}:
      opted_value(of, Walk.walk(f, Walk.Val{of, st}))

# every mode's walk says what it should, whatever the fuel
def follows(  # noqa: L001,S010 only proofs read it
  fuel: Nat,
  m: Walk.Mode,
  +tree: Held.Tree,
  pre: M.Pre(tree, m)
) -> M.Claim(tree, m, Walk.walk(fuel, m)):
  match fuel m:
    case 0n m:
      M.lost_claim(m, tree, pre)
    case 1n+(+fn) Walk.Top{S.Row{+name, +says, +presence, +of, +rest}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Row{name, says, presence, of, rest}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Row{name, says, presence, of, rest}, Walk.Cur{_, left, at}}))
      M.record_top(tree, S.Row{name, says, presence, of, rest}, left, at, {==},
        Walk.walk(fn, Walk.Record{S.Row{name, says, presence, of, rest},
        Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), False{}}),
        follows(fn, Walk.Record{S.Row{name, says, presence, of, rest},
          Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), False{}}, tree,
          record_pre(tree, S.Row{name, says, presence, of, rest}, proper, {==}, False{}, left, at,
          Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), R.token_ok(tree, left, at, Read.Start{}, [], 3, {==}))))
    case 1n+(+fn) Walk.Top{S.End{}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.End{}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.End{}, Walk.Cur{_, left, at}}))
      M.record_top(tree, S.End{}, left, at, {==}, Walk.walk(fn,
        Walk.Record{S.End{}, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), False{}}),
        follows(fn, Walk.Record{S.End{}, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), False{}}, tree,
          record_pre(tree, S.End{}, proper, {==}, False{}, left, at,
          Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), R.token_ok(tree, left, at, Read.Start{}, [], 3, {==}))))
    case 1n+(+fn) Walk.Top{S.Str{}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Str{}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Str{}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Str{}, left, at, {==}, Walk.walk(fn, Walk.Val{S.Str{}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Str{}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.One{+names}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.One{names}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.One{names}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.One{names}, left, at, {==}, Walk.walk(fn,
        Walk.Val{S.One{names}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.One{names}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Formed{+form}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Formed{form}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Formed{form}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Formed{form}, left, at, {==}, Walk.walk(fn,
        Walk.Val{S.Formed{form}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Formed{form}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Whole{+low, +high}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Whole{low, high}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Whole{low, high}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Whole{low, high}, left, at, {==}, Walk.walk(fn,
        Walk.Val{S.Whole{low, high}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Whole{low, high}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Signed{+low, +high}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Signed{low, high}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Signed{low, high}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Signed{low, high}, left, at, {==}, Walk.walk(fn,
        Walk.Val{S.Signed{low, high}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Signed{low, high}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Dec{}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Dec{}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Dec{}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Dec{}, left, at, {==}, Walk.walk(fn, Walk.Val{S.Dec{}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Dec{}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Flag{}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Flag{}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Flag{}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Flag{}, left, at, {==}, Walk.walk(fn, Walk.Val{S.Flag{}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Flag{}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Many{+of}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Many{of}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Many{of}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Many{of}, left, at, {==}, Walk.walk(fn,
        Walk.Val{S.Many{of}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Many{of}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Opt{+of}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Opt{of}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Opt{of}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Opt{of}, left, at, {==}, Walk.walk(fn,
        Walk.Val{S.Opt{of}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Opt{of}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Named{+name, +of}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Named{name, of}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Named{name, of}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Named{name, of}, left, at, {==}, Walk.walk(fn,
        Walk.Val{S.Named{name, of}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Named{name, of}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Strict{+of}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Strict{of}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Strict{of}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Strict{of}, left, at, {==}, Walk.walk(fn,
        Walk.Val{S.Strict{of}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Strict{of}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Obj{}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Obj{}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Obj{}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Obj{}, left, at, {==}, Walk.walk(fn, Walk.Val{S.Obj{}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Obj{}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Dict{+of}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Dict{of}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Dict{of}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Dict{of}, left, at, {==}, Walk.walk(fn,
        Walk.Val{S.Dict{of}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Dict{of}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Top{S.Any{}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Top{S.Any{}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Top{S.Any{}, Walk.Cur{_, left, at}}))
      M.top_val(tree, S.Any{}, left, at, {==}, Walk.walk(fn, Walk.Val{S.Any{}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{S.Any{}, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Val{S.Str{}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.Str{}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.Str{}, Walk.Cur{_, left, at}}))
      M.str_claim(tree, left, at, Walk.text(Walk.Cur{Held.held(tree), left, at}),
        M.read_text(tree, left, at, F.Rooted{}, []),
        pl => more => M.read_text(tree, left, at, pl, more))
    case 1n+(+fn) Walk.Val{S.One{+names}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.One{names}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.One{names}, Walk.Cur{_, left, at}}))
      M.one_claim(tree, left, at, names, Walk.text(Walk.Cur{Held.held(tree), left, at}),
        M.read_text(tree, left, at, F.Rooted{}, []),
        pl => more => M.read_text(tree, left, at, pl, more))
    case 1n+(+fn) Walk.Val{S.Formed{+form}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.Formed{form}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.Formed{form}, Walk.Cur{_, left, at}}))
      M.formed_claim(tree, left, at, form, Walk.text(Walk.Cur{Held.held(tree), left, at}),
        M.read_text(tree, left, at, F.Rooted{}, []),
        pl => more => M.read_text(tree, left, at, pl, more))
    case 1n+(+fn) Walk.Val{S.Whole{+low, +high}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.Whole{low, high}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.Whole{low, high}, Walk.Cur{_, left, at}}))
      M.whole_seen(tree, left, at, low, high, Walk.next(Walk.Cur{Held.held(tree), left, at}),
        R.next_blanked(tree, left, at, Read.Start{}, []), top => more => R.next_blanked(tree, left, at, top, more))
    case 1n+(+fn) Walk.Val{S.Signed{+low, +high}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.Signed{low, high}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.Signed{low, high}, Walk.Cur{_, left, at}}))
      M.signed_seen(tree, left, at, low, high, Walk.next(Walk.Cur{Held.held(tree), left, at}),
        R.next_blanked(tree, left, at, Read.Start{}, []), top => more => R.next_blanked(tree, left, at, top, more))
    case 1n+(+fn) Walk.Val{S.Dec{}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.Dec{}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.Dec{}, Walk.Cur{_, left, at}}))
      M.decimal_seen(tree, left, at, Walk.next(Walk.Cur{Held.held(tree), left, at}),
        R.next_blanked(tree, left, at, Read.Start{}, []), top => more => R.next_blanked(tree, left, at, top, more))
    case 1n+(+fn) Walk.Val{S.Flag{}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.Flag{}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.Flag{}, Walk.Cur{_, left, at}}))
      M.flag_seen(tree, left, at, Walk.next(Walk.Cur{Held.held(tree), left, at}),
        R.next_blanked(tree, left, at, Read.Start{}, []), top => more => R.next_blanked(tree, left, at, top, more))
    case 1n+(+fn) Walk.Val{S.Many{+of}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.Many{of}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.Many{of}, Walk.Cur{_, left, at}}))
      M.many_done(tree, of, left, at, Walk.arr(Walk.token(Walk.Cur{Held.held(tree), left, at}, 1)),
        M.opened(tree, left, at),
        Walk.walk(fn, Walk.Open{of, Walk.arr(Walk.token(Walk.Cur{Held.held(tree), left, at}, 1))}),
        follows(fn, Walk.Open{of, Walk.arr(Walk.token(Walk.Cur{Held.held(tree), left, at}, 1))}, tree,
          open_pre(tree, of, proper, left, at, Walk.arr(Walk.token(Walk.Cur{Held.held(tree), left, at}, 1)),
            M.opened(tree, left, at))))
    case 1n+(+fn) Walk.Val{S.Opt{+of}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.Opt{of}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.Opt{of}, Walk.Cur{_, left, at}}))
      opt_seen(tree, of, left, at, Walk.next(Walk.Cur{Held.held(tree), left, at}),
        R.next_blanked(tree, left, at, Read.Start{}, []), top => more => R.next_blanked(tree, left, at, top, more),
        Mem.rested(tree, left, at), Walk.walk(fn, Walk.Null{of,
          Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}),
        follows(fn, Walk.Null{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}, tree,
          null_pre(tree, of, proper, left, at, Walk.next(Walk.Cur{Held.held(tree), left, at}),
            R.next_blanked(tree, left, at, Read.Start{}, []),
            Mem.rested(tree, left, at))))
    case 1n+(+fn) Walk.Val{S.Named{+name, +of}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.Named{name, of}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.Named{name, of}, Walk.Cur{_, left, at}}))
      M.named_done(tree, name, of, left, at, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Val{S.Strict{+of}, Walk.Cur{words, +left, +at}}:
      (same, proper0) = pre
      +proper = {proper0 : {Declared.proper(S.Strict{of}) == True{} : Bool}}
      +record = {Bools.left(Declared.is_record(of), Declared.proper(of), proper)
        : {Declared.is_record(of) == True{} : Bool}}
      +inner = {Bools.right(Declared.is_record(of), Declared.proper(of), proper)
        : {Declared.proper(of) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.Strict{of}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.Strict{of}, Walk.Cur{_, left, at}}))
      M.strict_val(tree, of, left, at, inner,
        Walk.walk(fn, Walk.Record{of, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), False{}}),
        follows(fn, Walk.Record{of, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), False{}}, tree,
          record_pre(tree, of, inner, record, False{}, left, at,
            Walk.token(Walk.Cur{Held.held(tree), left, at}, 3),
            R.token_ok(tree, left, at, Read.Start{}, [], 3, {==}))))
    case 1n+(+fn) Walk.Val{S.Row{+name, +says, +presence, +of, +rest}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.Row{name, says, presence, of, rest}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.Row{name, says, presence, of, rest}, Walk.Cur{_, left, at}}))
      M.record_val(tree, S.Row{name, says, presence, of, rest}, left, at,
        Walk.walk(fn, Walk.Record{S.Row{name, says, presence, of, rest},
        Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), True{}}),
        follows(fn, Walk.Record{S.Row{name, says, presence, of, rest},
          Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), True{}}, tree,
          record_pre(tree, S.Row{name, says, presence, of, rest}, proper, {==}, True{}, left, at,
          Walk.token(Walk.Cur{Held.held(tree), left, at}, 3),
          R.token_ok(tree, left, at, Read.Start{}, [], 3, {==}))))
    case 1n+(+fn) Walk.Val{S.End{}, Walk.Cur{words, +left, +at}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Val{S.End{}, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Val{S.End{}, Walk.Cur{_, left, at}}))
      M.record_val(tree, S.End{}, left, at, Walk.walk(fn, Walk.Record{S.End{},
        Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), True{}}),
        follows(fn, Walk.Record{S.End{}, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3), True{}}, tree,
          record_pre(tree, S.End{}, proper, {==}, True{}, left, at, Walk.token(Walk.Cur{Held.held(tree), left, at}, 3),
          R.token_ok(tree, left, at, Read.Start{}, [], 3, {==}))))
    case 1n+(+fn) Walk.Val{S.Obj{}, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Val{S.Obj{}, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Val{S.Dict{+of}, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Val{S.Dict{of}, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Val{S.Any{}, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Val{S.Any{}, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Open{+of, Walk.Arr{Walk.Cur{words, +left, +at}, True{}, False{}}}:
      (same, proper0) = pre
      +proper = {proper0 : {Declared.proper(of) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Open{of, Walk.Arr{Walk.Cur{_, left, at}, True{}, False{}}},
          Walk.walk(1n+fn, Walk.Open{of, Walk.Arr{Walk.Cur{_, left, at}, True{}, False{}}}))
      M.open_items(tree, of, left, at, Walk.walk(fn, Walk.After{of,
        Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}), []}),
        M.items_claim(tree, of, left, at, [], Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
          follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)),
          Walk.walk(fn, Walk.After{of, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}), []}),
          follows(fn, Walk.After{of, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}), []}, tree,
            after_pre(tree, of, [], proper, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
              v => l => a => @+pl: F.Place -> @+more: List<&2,
                Parse.Frame> -> M.ValSpec(tree, pl, more, of, left, at, v, l, a),
              follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper))))))
    case 1n+(+fn) Walk.Open{+of, Walk.Arr{Walk.Cur{words, +left, +at}, True{}, True{}}}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Open{of, Walk.Arr{Walk.Cur{_, left, at}, True{}, True{}}},
          Walk.walk(1n+fn, Walk.Open{of, Walk.Arr{Walk.Cur{_, left, at}, True{}, True{}}}))
      M.open_end(tree, of, left, at)
    case 1n+(+fn) Walk.Open{+of, Walk.Arr{Walk.Cur{words, +left, +at}, False{}, True{}}}:
      M.lost_claim(Walk.Open{of, Walk.Arr{Walk.Cur{words, left, at}, False{}, True{}}}, tree, pre)
    case 1n+(+fn) Walk.Open{+of, Walk.Arr{Walk.Cur{words, +left, +at}, False{}, False{}}}:
      M.lost_claim(Walk.Open{of, Walk.Arr{Walk.Cur{words, left, at}, False{}, False{}}}, tree, pre)
    case 1n+(+fn) Walk.After{+of, Walk.Out{Walk.Cur{words, +left, +at}, Some{+value}}, +acc}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.After{of, Walk.Out{Walk.Cur{_, left, at}, Some{value}}, acc},
          Walk.walk(1n+fn, Walk.After{of, Walk.Out{Walk.Cur{_, left, at}, Some{value}}, acc}))
      M.after_claim(tree, of, left, at, value, acc, Walk.token(Walk.Cur{Held.held(tree), left, at}, 6),
        R.token_ok(tree, left, at, Read.Start{}, [], 6, {==}),
        more => before => R.token_ok(tree, left, at, Read.Open{Parse.FArr{before, Parse.SComma{}}}, more, 6, {==}),
        e => Mem.token_stops(tree, left, at, 6, {==}, e), M.back_token(tree, left, at, 6),
        Walk.walk(fn, Walk.Comma{of, Walk.token(Walk.Cur{Held.held(tree), left, at}, 6), value <> acc}),
        follows(fn, Walk.Comma{of, Walk.token(Walk.Cur{Held.held(tree), left, at}, 6), value <> acc}, tree,
          comma_pre(tree, of, value <> acc, proper, left, at, Walk.token(Walk.Cur{Held.held(tree), left, at}, 6),
            R.token_ok(tree, left, at, Read.Start{}, [], 6, {==}))))
    case 1n+(+fn) Walk.After{+of, Walk.Out{Walk.Cur{words, +left, +at}, None{}}, +acc}:
      M.lost_claim(Walk.After{of, Walk.Out{Walk.Cur{words, left, at}, None{}}, acc}, tree, pre)
    case 1n+(+fn) Walk.Comma{+of, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +acc}:
      (same, proper0) = pre
      +proper = {proper0 : {Declared.proper(of) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Comma{of, Walk.Past{Walk.Cur{_, left, at}, True{}}, acc},
          Walk.walk(1n+fn, Walk.Comma{of, Walk.Past{Walk.Cur{_, left, at}, True{}}, acc}))
      M.items_claim(tree, of, left, at, acc, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)),
        Walk.walk(fn, Walk.After{of, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}), acc}),
        follows(fn, Walk.After{of, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}), acc}, tree,
          after_pre(tree, of, acc, proper, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
            v => l => a => @+pl: F.Place -> @+more: List<&2,
              Parse.Frame> -> M.ValSpec(tree, pl, more, of, left, at, v, l, a),
            follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))))
    case 1n+(+fn) Walk.Comma{+of, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +acc}:
      (same, proper) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Comma{of, Walk.Past{Walk.Cur{_, left, at}, False{}}, acc},
          Walk.walk(1n+fn, Walk.Comma{of, Walk.Past{Walk.Cur{_, left, at}, False{}}, acc}))
      M.end_claim(tree, of, left, at, acc, Walk.token(Walk.Cur{Held.held(tree), left, at}, 2),
        R.token_ok(tree, left, at, Read.Start{}, [], 2, {==}),
        more => before => R.token_ok(tree, left, at, Read.Open{Parse.FArr{before, Parse.SComma{}}}, more, 2, {==}),
        e => Mem.token_stops(tree, left, at, 2, {==}, e))
    case 1n+(+fn) Walk.Null{+of, Walk.Perhaps{Walk.Cur{words, +left, +at}, True{}}}:
      (same, _) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Null{of, Walk.Perhaps{Walk.Cur{_, left, at}, True{}}},
          Walk.walk(1n+fn, Walk.Null{of, Walk.Perhaps{Walk.Cur{_, left, at}, True{}}}))
      M.null_claim(tree, of, left, at)
    case 1n+(+fn) Walk.Null{+of, Walk.Perhaps{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (proper, (blank, other))) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Null{of, Walk.Perhaps{Walk.Cur{_, left, at}, False{}}},
          Walk.walk(1n+fn, Walk.Null{of, Walk.Perhaps{Walk.Cur{_, left, at}, False{}}}))
      M.just_claim(tree, of, left, at, blank, other, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper)))
    case 1n+(+fn) Walk.Opted{of, perhaps}:
      Empty.absurd(Unit, pre)
    case 1n+(+fn) Walk.Record{S.Row{+name, +says, +presence, +of, +rest},
      Walk.Past{Walk.Cur{words, +left, +at}, True{}},
      +skips}:
      (same, (proper0, record0)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, presence, of, rest}) == True{} : Bool}}
      +record = {record0 : {Declared.is_record(S.Row{name, says, presence, of, rest}) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Record{S.Row{name, says, presence, of, rest}, Walk.Past{Walk.Cur{_, left, at}, True{}},
          skips}, Walk.walk(1n+fn, Walk.Record{S.Row{name, says, presence, of, rest},
          Walk.Past{Walk.Cur{_, left, at}, True{}}, skips}))
      record_opened(tree, S.Row{name, says, presence, of, rest}, skips, left, at,
        Walk.walk(fn, Walk.Again{S.Row{name, says, presence, of, rest}, skips, left, at,
        Walk.walk(fn, Walk.Fields{S.Row{name, says, presence, of, rest}, S.Row{name, says, presence, of, rest}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}})}),
        A.again_join(tree, S.Row{name, says, presence, of, rest}, skips, left, at,
        Walk.walk(fn, Walk.Fields{S.Row{name, says, presence, of, rest}, S.Row{name, says, presence, of, rest}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Fields{S.Row{name, says, presence, of, rest}, S.Row{name, says, presence, of, rest}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}}, tree,
          ({==}, (proper, (record, Sh.within_self(Declared.names(S.Row{name, says, presence, of, rest})))))),
        Walk.walk(fn, Walk.Again{S.Row{name, says, presence, of, rest}, skips, left, at,
        Walk.walk(fn, Walk.Fields{S.Row{name, says, presence, of, rest}, S.Row{name, says, presence, of, rest}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}})}),
        follows(fn, Walk.Again{S.Row{name, says, presence, of, rest}, skips, left, at,
        Walk.walk(fn, Walk.Fields{S.Row{name, says, presence, of, rest}, S.Row{name, says, presence, of, rest}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}})}, tree,
          A.again_pre(tree, S.Row{name, says, presence, of, rest}, skips, left, at,
            Walk.walk(fn, Walk.Fields{S.Row{name, says, presence, of, rest}, S.Row{name, says, presence, of, rest},
              skips,
        True{}, Walk.Cur{Held.held(tree), left, at}}),
            M.words_of(S.Of(S.Row{name, says, presence, of, rest}), tree,
              Walk.walk(fn, Walk.Fields{S.Row{name, says, presence, of, rest}, S.Row{name, says, presence, of, rest},
                skips,
        True{}, Walk.Cur{Held.held(tree), left, at}}),
              v => l => a => M.FieldsSpec(tree, S.Row{name, says, presence, of, rest},
                S.Row{name, says, presence, of, rest}, skips, True{}, left, at,
                v, l, a),
              follows(fn, Walk.Fields{S.Row{name, says, presence, of, rest}, S.Row{name, says, presence, of, rest},
                skips,
        True{}, Walk.Cur{Held.held(tree), left, at}}, tree,
                ({==}, (proper, (record, Sh.within_self(Declared.names(S.Row{name, says, presence, of, rest}))))))),
            proper, record))))
    case 1n+(+fn) Walk.Record{S.Row{+name, +says, +presence, +of, +rest},
      Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Row{name, says, presence, of, rest}, Walk.Past{Walk.Cur{words, left, at}, False{}},
        skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.End{}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (same, (proper0, record0)) = pre
      +proper = {proper0 : {Declared.proper(S.End{}) == True{} : Bool}}
      +record = {record0 : {Declared.is_record(S.End{}) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Record{S.End{}, Walk.Past{Walk.Cur{_, left, at}, True{}}, skips},
          Walk.walk(1n+fn, Walk.Record{S.End{}, Walk.Past{Walk.Cur{_, left, at}, True{}}, skips}))
      record_opened(tree, S.End{}, skips, left, at,
        Walk.walk(fn, Walk.Again{S.End{}, skips, left, at,
        Walk.walk(fn, Walk.Fields{S.End{}, S.End{}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}})}),
        A.again_join(tree, S.End{}, skips, left, at,
        Walk.walk(fn, Walk.Fields{S.End{}, S.End{}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Fields{S.End{}, S.End{}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}}, tree,
          ({==}, (proper, (record, Sh.within_self(Declared.names(S.End{})))))),
        Walk.walk(fn, Walk.Again{S.End{}, skips, left, at,
        Walk.walk(fn, Walk.Fields{S.End{}, S.End{}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}})}),
        follows(fn, Walk.Again{S.End{}, skips, left, at,
        Walk.walk(fn, Walk.Fields{S.End{}, S.End{}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}})}, tree,
          A.again_pre(tree, S.End{}, skips, left, at,
            Walk.walk(fn, Walk.Fields{S.End{}, S.End{}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}}),
            M.words_of(S.Of(S.End{}), tree,
              Walk.walk(fn, Walk.Fields{S.End{}, S.End{}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}}),
              v => l => a => M.FieldsSpec(tree, S.End{}, S.End{}, skips, True{}, left, at,
                v, l, a),
              follows(fn, Walk.Fields{S.End{}, S.End{}, skips,
        True{}, Walk.Cur{Held.held(tree), left, at}}, tree,
                ({==}, (proper, (record, Sh.within_self(Declared.names(S.End{}))))))),
            proper, record))))
    case 1n+(+fn) Walk.Record{S.End{}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.End{}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Str{}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Str{}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Str{}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Str{}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Str{}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.One{+nameds}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.One{nameds}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.One{nameds}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Formed{+form}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Formed{form}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Formed{form}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.One{+nameds}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.One{nameds}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Formed{+form}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Formed{form}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Whole{+low, +high}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Whole{low, high}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Whole{low, high}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Whole{+low, +high}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Whole{low, high}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Signed{+low, +high}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Signed{low, high}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Signed{low, high}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Signed{+low, +high}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Signed{low, high}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Dec{}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Dec{}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Dec{}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Dec{}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Dec{}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Flag{}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Flag{}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Flag{}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Flag{}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Flag{}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Many{+of}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Many{of}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Many{of}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Many{+of}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Many{of}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Opt{+of}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Opt{of}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Opt{of}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Opt{+of}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Opt{of}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Named{+named, +of}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Named{named, of}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Named{named, of}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Strict{+of}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Strict{of}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Strict{of}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Named{+named, +of}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Named{named, of}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Strict{+of}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Strict{of}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Obj{}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Obj{}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Obj{}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Dict{+of}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Dict{of}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Dict{of}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Obj{}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Obj{}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Dict{+of}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Dict{of}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Record{S.Any{}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}, +skips}:
      (_, (_, no)) = pre
      no_record(M.Claim(tree, Walk.Record{S.Any{}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips},
        Walk.walk(1n+fn, Walk.Record{S.Any{}, Walk.Past{Walk.Cur{words, left, at}, True{}}, skips})), no)
    case 1n+(+fn) Walk.Record{S.Any{}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}, +skips}:
      M.lost_claim(Walk.Record{S.Any{}, Walk.Past{Walk.Cur{words, left, at}, False{}}, skips}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.End{}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      (same, _) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Fields{S.End{}, record, skips, first, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Fields{S.End{}, record, skips, first, Walk.Cur{_, left, at}}))
      M.fields_end(tree, record, skips, first, left, at, Walk.token(Walk.Cur{Held.held(tree), left, at}, 4),
        R.token_ok(tree, left, at, Read.Start{}, [], 4, {==}),
        more => pairs => R.token_ok(tree, left, at, Mem.obj_top(first, pairs), more, 4, {==}),
        e => Mem.token_stops(tree, left, at, 4, {==}, e), M.back_token(tree, left, at, 4),
        Walk.walk(fn, Walk.Shut{record, skips, first, Walk.token(Walk.Cur{Held.held(tree), left, at}, 4)}),
        follows(fn, Walk.Shut{record, skips, first, Walk.token(Walk.Cur{Held.held(tree), left, at}, 4)}, tree,
          shut_pre(tree, record, skips, first, left, at, Walk.token(Walk.Cur{Held.held(tree), left, at}, 4),
            R.token_ok(tree, left, at, Read.Start{}, [], 4, {==}))))
    case 1n+(+fn) Walk.Fields{S.Row{+name, +says, +presence, +of, +rest}, +record, +skips, +first,
      Walk.Cur{words, +left, +at}}:
      (same, (proper, (_, within))) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Fields{S.Row{name, says, presence, of, rest}, record, skips, first, Walk.Cur{_, left, at}},
          Walk.walk(1n+fn, Walk.Fields{S.Row{name, says, presence, of, rest}, record, skips, first,
          Walk.Cur{_, left, at}}))
      M.fields_row(tree, name, says, presence, of, rest, record, skips, first, left, at,
        Walk.try.member(first, name, Walk.Cur{Held.held(tree), left, at}),
        Mem.try_member(first, tree, left, at, name, V.JNil{}, []),
        more => pairs => Mem.try_member(first, tree, left, at, name, pairs, more),
        e => later => M.try_stops(first, tree, left, at, name, e, later),
        Walk.walk(fn, Walk.Field{name, says, presence, of, rest, record, skips, first,
          Walk.try.member(first, name, Walk.Cur{Held.held(tree), left, at})}),
        tried_claim(tree, name, says, presence, of, rest, record, skips, first,
          Walk.try.member(first, name, Walk.Cur{Held.held(tree), left, at}),
          Walk.walk(fn, Walk.Field{name, says, presence, of, rest, record, skips, first,
            Walk.try.member(first, name, Walk.Cur{Held.held(tree), left, at})}),
          follows(fn, Walk.Field{name, says, presence, of, rest, record, skips, first,
            Walk.try.member(first, name, Walk.Cur{Held.held(tree), left, at})}, tree,
            field_pre(tree, name, says, presence, of, rest, record, skips, first, left, at, proper, within,
              Walk.try.member(first, name, Walk.Cur{Held.held(tree), left, at}),
              Mem.try_member(first, tree, left, at, name, V.JNil{}, [])))))
    case 1n+(+fn) Walk.Fields{S.Str{}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Str{}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.One{+nameds}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.One{nameds}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Formed{+form}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Formed{form}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Whole{+low, +high}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Whole{low, high}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Signed{+low, +high}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Signed{low, high}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Dec{}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Dec{}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Flag{}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Flag{}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Many{+of}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Many{of}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Opt{+of}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Opt{of}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Named{+named, +of}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Named{named, of}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Strict{+of}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Strict{of}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Obj{}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Obj{}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Dict{+of}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Dict{of}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Fields{S.Any{}, +record, +skips, +first, Walk.Cur{words, +left, +at}}:
      M.lost_claim(Walk.Fields{S.Any{}, record, skips, first, Walk.Cur{words, left, at}}, tree, pre)
    case 1n+(+fn) Walk.Field{+name, +says, S.Needed{}, +of, +rest, +record, +skips, +first,
      Walk.Try{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper0, within)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, S.Needed{}, of, rest}) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Field{name, says, S.Needed{}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, True{}}}, Walk.walk(1n+fn,
          Walk.Field{name, says, S.Needed{}, of, rest, record, skips, first, Walk.Try{Walk.Cur{_, left, at}, True{}}}))
      M.present_claim(tree, name, S.Needed{}, of, rest, record, skips, left, at,
        Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
        M.slots_needed(tree, name, of, left, at, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
          follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree,
            ({==}, Sh.proper_of(name, of, rest, proper)))),
        Walk.walk(fn, Walk.Then{S.Needed{}, of, rest, record, skips, False{},
          Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}})}),
        follows(fn, Walk.Then{S.Needed{}, of, rest, record, skips, False{},
          Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}})}, tree,
          then_pre(tree, S.Needed{}, of, rest, record, skips, False{},
            Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
            v => l => a => @+pl: F.Place -> @+more: List<&2,
              Parse.Frame> -> M.ValSpec(tree, pl, more, of, left, at, v, l, a),
            follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree,
              ({==}, Sh.proper_of(name, of, rest, proper))),
            Sh.proper_rest(name, of, rest, proper), Sh.record_of(name, of, rest, proper),
            within_rest(name, rest, record, within))))
    case 1n+(+fn) Walk.Field{+name, +says, S.Optional{}, +of, +rest, +record, +skips, +first,
      Walk.Try{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper0, within)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, S.Optional{}, of, rest}) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Field{name, says, S.Optional{}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, True{}}}, Walk.walk(1n+fn,
          Walk.Field{name, says, S.Optional{}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, True{}}}))
      %Equal.sym(Walk.Out<Maybe<&2, S.Of(of)>>, Walk.walk(fn,
        Walk.Opted{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}),
          M.cleared.out(of, Walk.walk(fn, Walk.Null{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))})),
          opted_same(fn, of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at})))) :
        M.Claim(tree, Walk.Field{name, says, S.Optional{}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{Held.held(tree), left, at}, True{}}},
          Walk.walk(fn, Walk.Then{S.Optional{}, of, rest, record, skips, False{}, _}))
      M.present_claim(tree, name, S.Optional{}, of, rest, record, skips, left, at,
        M.cleared.out(of, Walk.walk(fn, Walk.Null{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))})),
        M.slots_optional(tree, name, of, left, at, Walk.walk(fn,
          Walk.Null{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}),
          opt_seen(tree, of, left, at, Walk.next(Walk.Cur{Held.held(tree), left, at}),
            R.next_blanked(tree, left, at, Read.Start{}, []), top => more => R.next_blanked(tree, left, at, top, more),
            Mem.rested(tree, left, at), Walk.walk(fn, Walk.Null{of,
              Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}),
            follows(fn, Walk.Null{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}, tree,
              null_pre(tree, of, Sh.proper_of(name, of, rest, proper), left, at,
                Walk.next(Walk.Cur{Held.held(tree), left, at}),
                R.next_blanked(tree, left, at, Read.Start{}, []), Mem.rested(tree, left, at))))),
        Walk.walk(fn, Walk.Then{S.Optional{}, of, rest, record, skips, False{},
          M.cleared.out(of, Walk.walk(fn, Walk.Null{of, Walk.perhaps(
            Walk.next(Walk.Cur{Held.held(tree), left, at}))}))}),
        follows(fn, Walk.Then{S.Optional{}, of, rest, record, skips, False{},
          M.cleared.out(of, Walk.walk(fn, Walk.Null{of, Walk.perhaps(
            Walk.next(Walk.Cur{Held.held(tree), left, at}))}))}, tree,
          then_pre(tree, S.Optional{}, of, rest, record, skips, False{},
            M.cleared.out(of, Walk.walk(fn, Walk.Null{of, Walk.perhaps(
              Walk.next(Walk.Cur{Held.held(tree), left, at}))})),
            v => l => a => @+more: List<&2, Parse.Frame> -> @+pairs: V.Json ->
              M.Slot(tree, name, S.Optional{}, of, left, at, v, l, a, more, pairs),
        M.slots_optional(tree, name, of, left, at, Walk.walk(fn,
          Walk.Null{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}),
          opt_seen(tree, of, left, at, Walk.next(Walk.Cur{Held.held(tree), left, at}),
            R.next_blanked(tree, left, at, Read.Start{}, []), top => more => R.next_blanked(tree, left, at, top, more),
            Mem.rested(tree, left, at), Walk.walk(fn, Walk.Null{of,
              Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}),
            follows(fn, Walk.Null{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}, tree,
              null_pre(tree, of, Sh.proper_of(name, of, rest, proper), left, at,
                Walk.next(Walk.Cur{Held.held(tree), left, at}),
                R.next_blanked(tree, left, at, Read.Start{}, []), Mem.rested(tree, left, at))))),
            Sh.proper_rest(name, of, rest, proper), Sh.record_of(name, of, rest, proper),
            within_rest(name, rest, record, within))))
    case 1n+(+fn) Walk.Field{+name, +says, S.Omittable{}, +of, +rest, +record, +skips, +first,
      Walk.Try{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper0, within)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, S.Omittable{}, of, rest}) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Field{name, says, S.Omittable{}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, True{}}}, Walk.walk(1n+fn,
          Walk.Field{name, says, S.Omittable{}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, True{}}}))
      M.present_claim(tree, name, S.Omittable{}, of, rest, record, skips, left, at,
        Walk.just(S.Of(of), Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}})),
        M.slots_omittable(tree, name, of, left, at, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
          follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree,
            ({==}, Sh.proper_of(name, of, rest, proper)))),
        Walk.walk(fn, Walk.Then{S.Omittable{}, of, rest, record, skips, False{},
          Walk.just(S.Of(of), Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}))}),
        follows(fn, Walk.Then{S.Omittable{}, of, rest, record, skips, False{},
          Walk.just(S.Of(of), Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}))}, tree,
          then_pre(tree, S.Omittable{}, of, rest, record, skips, False{},
            Walk.just(S.Of(of), Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}})),
            _v => _l => _a => Unit,
            M.just_done(S.Of(of), tree, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
              v => l => a => @+pl: F.Place -> @+more: List<&2,
                Parse.Frame> -> M.ValSpec(tree, pl, more, of, left, at, v, l, a),
              follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree,
                ({==}, Sh.proper_of(name, of, rest, proper)))),
            Sh.proper_rest(name, of, rest, proper), Sh.record_of(name, of, rest, proper),
            within_rest(name, rest, record, within))))
    case 1n+(+fn) Walk.Field{+name, +says, S.Or{+value}, +of, +rest, +record, +skips, +first,
      Walk.Try{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper0, within)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, S.Or{value}, of, rest}) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Field{name, says, S.Or{value}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, True{}}}, Walk.walk(1n+fn,
          Walk.Field{name, says, S.Or{value}, of, rest, record, skips, first, Walk.Try{Walk.Cur{_, left, at}, True{}}}))
      M.present_claim(tree, name, S.Or{value}, of, rest, record, skips, left, at,
        Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
        M.slots_or(tree, name, value, of, left, at, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
          follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree,
            ({==}, Sh.proper_of(name, of, rest, proper)))),
        Walk.walk(fn, Walk.Then{S.Or{value}, of, rest, record, skips, False{},
          Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}})}),
        follows(fn, Walk.Then{S.Or{value}, of, rest, record, skips, False{},
          Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}})}, tree,
          then_pre(tree, S.Or{value}, of, rest, record, skips, False{},
            Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
            v => l => a => @+pl: F.Place -> @+more: List<&2,
              Parse.Frame> -> M.ValSpec(tree, pl, more, of, left, at, v, l, a),
            follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree,
              ({==}, Sh.proper_of(name, of, rest, proper))),
            Sh.proper_rest(name, of, rest, proper), Sh.record_of(name, of, rest, proper),
            within_rest(name, rest, record, within))))
    case 1n+(+fn) Walk.Field{+name, +says, S.Needed{}, +of, +rest, +record, +skips, +first,
      Walk.Try{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (proper0, within0)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, S.Needed{}, of, rest}) == True{} : Bool}}
      +within = {within0 : {Sh.within(Declared.names(S.Row{name, says, S.Needed{}, of, rest}), Declared.names(record))
        == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Field{name, says, S.Needed{}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, False{}}}, Walk.walk(1n+fn,
          Walk.Field{name, says, S.Needed{}, of, rest, record, skips, first, Walk.Try{Walk.Cur{_, left, at}, False{}}}))
      M.skipped_fields(tree, S.Row{name, says, S.Needed{}, of, rest}, record, skips, first, left, at,
        Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
        Mem.skip_member(skips, first, tree, left, at, record, V.JNil{}, []),
        more => pairs => Mem.skip_member(skips, first, tree, left, at, record, pairs, more),
        e => later => skip_stops(skips, record, first, tree, left, at, e, later),
        e => M.went_skips(skips, record, first, left, at, Held.held(tree), e), {==}, proper, within,
        Walk.walk(fn, Walk.Miss{name, says, S.Needed{}, of, rest, record, skips, first,
          Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}),
        miss_claim(tree, name, says, S.Needed{}, of, rest, record, skips, first,
          Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
          Walk.walk(fn, Walk.Miss{name, says, S.Needed{}, of, rest, record, skips, first,
            Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}),
          follows(fn, Walk.Miss{name, says, S.Needed{}, of, rest, record, skips, first,
            Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}, tree,
            miss_pre(tree, name, says, S.Needed{}, of, rest, record, skips, first, left, at, proper, within,
              Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
              Mem.skip_member(skips, first, tree, left, at, record, V.JNil{}, [])))))
    case 1n+(+fn) Walk.Field{+name, +says, S.Optional{}, +of, +rest, +record, +skips, +first,
      Walk.Try{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (proper0, within0)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, S.Optional{}, of, rest}) == True{} : Bool}}
      +within = {within0 : {Sh.within(Declared.names(S.Row{name, says, S.Optional{}, of, rest}), Declared.names(record))
        == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Field{name, says, S.Optional{}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, False{}}}, Walk.walk(1n+fn,
          Walk.Field{name, says, S.Optional{}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, False{}}}))
      M.skipped_fields(tree, S.Row{name, says, S.Optional{}, of, rest}, record, skips, first, left, at,
        Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
        Mem.skip_member(skips, first, tree, left, at, record, V.JNil{}, []),
        more => pairs => Mem.skip_member(skips, first, tree, left, at, record, pairs, more),
        e => later => skip_stops(skips, record, first, tree, left, at, e, later),
        e => M.went_skips(skips, record, first, left, at, Held.held(tree), e), {==}, proper, within,
        Walk.walk(fn, Walk.Miss{name, says, S.Optional{}, of, rest, record, skips, first,
          Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}),
        miss_claim(tree, name, says, S.Optional{}, of, rest, record, skips, first,
          Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
          Walk.walk(fn, Walk.Miss{name, says, S.Optional{}, of, rest, record, skips, first,
            Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}),
          follows(fn, Walk.Miss{name, says, S.Optional{}, of, rest, record, skips, first,
            Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}, tree,
            miss_pre(tree, name, says, S.Optional{}, of, rest, record, skips, first, left, at, proper, within,
              Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
              Mem.skip_member(skips, first, tree, left, at, record, V.JNil{}, [])))))
    case 1n+(+fn) Walk.Field{+name, +says, S.Omittable{}, +of, +rest, +record, +skips, +first,
      Walk.Try{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (proper0, within0)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, S.Omittable{}, of, rest}) == True{} : Bool}}
      +within = {within0 : {Sh.within(Declared.names(S.Row{name, says, S.Omittable{}, of, rest}),
        Declared.names(record))
        == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Field{name, says, S.Omittable{}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, False{}}}, Walk.walk(1n+fn,
          Walk.Field{name, says, S.Omittable{}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, False{}}}))
      M.skipped_fields(tree, S.Row{name, says, S.Omittable{}, of, rest}, record, skips, first, left, at,
        Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
        Mem.skip_member(skips, first, tree, left, at, record, V.JNil{}, []),
        more => pairs => Mem.skip_member(skips, first, tree, left, at, record, pairs, more),
        e => later => skip_stops(skips, record, first, tree, left, at, e, later),
        e => M.went_skips(skips, record, first, left, at, Held.held(tree), e), {==}, proper, within,
        Walk.walk(fn, Walk.Miss{name, says, S.Omittable{}, of, rest, record, skips, first,
          Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}),
        miss_claim(tree, name, says, S.Omittable{}, of, rest, record, skips, first,
          Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
          Walk.walk(fn, Walk.Miss{name, says, S.Omittable{}, of, rest, record, skips, first,
            Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}),
          follows(fn, Walk.Miss{name, says, S.Omittable{}, of, rest, record, skips, first,
            Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}, tree,
            miss_pre(tree, name, says, S.Omittable{}, of, rest, record, skips, first, left, at, proper, within,
              Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
              Mem.skip_member(skips, first, tree, left, at, record, V.JNil{}, [])))))
    case 1n+(+fn) Walk.Field{+name, +says, S.Or{+value}, +of, +rest, +record, +skips, +first,
      Walk.Try{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (proper0, within0)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, S.Or{value}, of, rest}) == True{} : Bool}}
      +within = {within0 : {Sh.within(Declared.names(S.Row{name, says, S.Or{value}, of, rest}), Declared.names(record))
        == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Field{name, says, S.Or{value}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, False{}}}, Walk.walk(1n+fn,
          Walk.Field{name, says, S.Or{value}, of, rest, record, skips, first,
          Walk.Try{Walk.Cur{_, left, at}, False{}}}))
      M.skipped_fields(tree, S.Row{name, says, S.Or{value}, of, rest}, record, skips, first, left, at,
        Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
        Mem.skip_member(skips, first, tree, left, at, record, V.JNil{}, []),
        more => pairs => Mem.skip_member(skips, first, tree, left, at, record, pairs, more),
        e => later => skip_stops(skips, record, first, tree, left, at, e, later),
        e => M.went_skips(skips, record, first, left, at, Held.held(tree), e), {==}, proper, within,
        Walk.walk(fn, Walk.Miss{name, says, S.Or{value}, of, rest, record, skips, first,
          Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}),
        miss_claim(tree, name, says, S.Or{value}, of, rest, record, skips, first,
          Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
          Walk.walk(fn, Walk.Miss{name, says, S.Or{value}, of, rest, record, skips, first,
            Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}),
          follows(fn, Walk.Miss{name, says, S.Or{value}, of, rest, record, skips, first,
            Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}, tree,
            miss_pre(tree, name, says, S.Or{value}, of, rest, record, skips, first, left, at, proper, within,
              Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
              Mem.skip_member(skips, first, tree, left, at, record, V.JNil{}, [])))))
    case 1n+(+fn) Walk.Miss{+name, +says, S.Needed{}, +of, +rest, +record, +skips, +first,
      Walk.Skipped{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper, within)) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Miss{name, says, S.Needed{}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, True{}}}, Walk.walk(1n+fn,
          Walk.Miss{name, says, S.Needed{}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, True{}}}))
      follows(fn, Walk.Fields{S.Row{name, says, S.Needed{}, of, rest}, record, skips, False{},
        Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, (proper, ({==}, within))))
    case 1n+(+fn) Walk.Miss{+name, +says, S.Optional{}, +of, +rest, +record, +skips, +first,
      Walk.Skipped{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper, within)) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Miss{name, says, S.Optional{}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, True{}}}, Walk.walk(1n+fn,
          Walk.Miss{name, says, S.Optional{}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, True{}}}))
      follows(fn, Walk.Fields{S.Row{name, says, S.Optional{}, of, rest}, record, skips, False{},
        Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, (proper, ({==}, within))))
    case 1n+(+fn) Walk.Miss{+name, +says, S.Omittable{}, +of, +rest, +record, +skips, +first,
      Walk.Skipped{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper, within)) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Miss{name, says, S.Omittable{}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, True{}}}, Walk.walk(1n+fn,
          Walk.Miss{name, says, S.Omittable{}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, True{}}}))
      follows(fn, Walk.Fields{S.Row{name, says, S.Omittable{}, of, rest}, record, skips, False{},
        Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, (proper, ({==}, within))))
    case 1n+(+fn) Walk.Miss{+name, +says, S.Or{+value}, +of, +rest, +record, +skips, +first,
      Walk.Skipped{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper, within)) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Miss{name, says, S.Or{value}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, True{}}}, Walk.walk(1n+fn,
          Walk.Miss{name, says, S.Or{value}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, True{}}}))
      follows(fn, Walk.Fields{S.Row{name, says, S.Or{value}, of, rest}, record, skips, False{},
        Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, (proper, ({==}, within))))
    case 1n+(+fn) Walk.Miss{+name, +says, S.Optional{}, +of, +rest, +record, +skips, +first,
      Walk.Skipped{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (proper0, within0)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, S.Optional{}, of, rest}) == True{} : Bool}}
      +within = {within0 : {Sh.within(Declared.names(S.Row{name, says, S.Optional{}, of, rest}), Declared.names(record))
        == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Miss{name, says, S.Optional{}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, False{}}}, Walk.walk(1n+fn,
          Walk.Miss{name, says, S.Optional{}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, False{}}}))
      M.absent_claim(tree, name, says, S.Optional{}, of, rest, record, skips, first, left, at, Some{None{}}, proper,
        within,
        M.optional_holds(of), Walk.walk(fn, Walk.Then{S.Optional{}, of, rest, record, skips, first,
          Walk.Out{Walk.Cur{Held.held(tree), left, at}, Some{None{}}}}),
        follows(fn, Walk.Then{S.Optional{}, of, rest, record, skips, first,
          Walk.Out{Walk.Cur{Held.held(tree), left, at}, Some{None{}}}}, tree,
          ({==}, (Sh.proper_rest(name, of, rest, proper), (Sh.record_of(name, of, rest, proper),
            within_rest(name, rest, record, within))))))
    case 1n+(+fn) Walk.Miss{+name, +says, S.Omittable{}, +of, +rest, +record, +skips, +first,
      Walk.Skipped{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (proper0, within0)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, S.Omittable{}, of, rest}) == True{} : Bool}}
      +within = {within0 : {Sh.within(Declared.names(S.Row{name, says, S.Omittable{}, of, rest}),
        Declared.names(record))
        == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Miss{name, says, S.Omittable{}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, False{}}}, Walk.walk(1n+fn,
          Walk.Miss{name, says, S.Omittable{}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, False{}}}))
      M.absent_claim(tree, name, says, S.Omittable{}, of, rest, record, skips, first, left, at,
        Some{None{}}, proper, within,
        M.omittable_holds(of), Walk.walk(fn, Walk.Then{S.Omittable{}, of, rest, record, skips, first,
          Walk.Out{Walk.Cur{Held.held(tree), left, at}, Some{None{}}}}),
        follows(fn, Walk.Then{S.Omittable{}, of, rest, record, skips, first,
          Walk.Out{Walk.Cur{Held.held(tree), left, at}, Some{None{}}}},
          tree,
          ({==}, (Sh.proper_rest(name, of, rest, proper), (Sh.record_of(name, of, rest, proper),
            within_rest(name, rest, record, within))))))
    case 1n+(+fn) Walk.Miss{+name, +says, S.Or{+value}, +of, +rest, +record, +skips, +first,
      Walk.Skipped{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (proper0, within0)) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, S.Or{value}, of, rest}) == True{} : Bool}}
      +within = {within0 : {Sh.within(Declared.names(S.Row{name, says, S.Or{value}, of, rest}), Declared.names(record))
        == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Miss{name, says, S.Or{value}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, False{}}}, Walk.walk(1n+fn,
          Walk.Miss{name, says, S.Or{value}, of, rest, record, skips, first,
          Walk.Skipped{Walk.Cur{_, left, at}, False{}}}))
      M.absent_claim(tree, name, says, S.Or{value}, of, rest, record, skips, first, left, at,
        Quick.first(S.Of(of), Quick.read.turns(of, [value], of)), proper, within,
        {==}, Walk.walk(fn, Walk.Then{S.Or{value}, of, rest, record, skips, first,
          Walk.Out{Walk.Cur{Held.held(tree), left, at}, Quick.first(S.Of(of), Quick.read.turns(of, [value], of))}}),
        follows(fn, Walk.Then{S.Or{value}, of, rest, record, skips, first,
          Walk.Out{Walk.Cur{Held.held(tree), left, at}, Quick.first(S.Of(of), Quick.read.turns(of, [value], of))}},
          tree,
          ({==}, (Sh.proper_rest(name, of, rest, proper), (Sh.record_of(name, of, rest, proper),
            within_rest(name, rest, record, within))))))
    case 1n+(+fn) Walk.Miss{+name, +says, S.Needed{}, +of, +rest, +record, +skips, +first,
      Walk.Skipped{Walk.Cur{words, +left, +at}, False{}}}:
      (same, _) = pre
      (same, Unit{})
    case 1n+(+fn) Walk.Then{+presence, +of, +rest, +record, +skips, +first,
      Walk.Out{Walk.Cur{words, +left, +at}, Some{+value}}}:
      (same, (proper, (record_is, within))) = pre
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Then{presence, of, rest, record, skips, first, Walk.Out{Walk.Cur{_, left, at}, Some{value}}},
          Walk.walk(1n+fn, Walk.Then{presence, of, rest, record, skips, first,
          Walk.Out{Walk.Cur{_, left, at}, Some{value}}}))
      M.then_pair(tree, S.Held(presence, S.Of(of)), rest, record, skips, first, left, at, value,
        Walk.walk(fn, Walk.Fields{rest, record, skips, first, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Fields{rest, record, skips, first, Walk.Cur{Held.held(tree), left, at}}, tree,
          ({==}, (proper, (record_is, within)))))
    case 1n+(+fn) Walk.Then{+presence, +of, +rest, +record, +skips, +first,
      Walk.Out{Walk.Cur{words, +left, +at}, None{}}}:
      M.lost_claim(Walk.Then{presence, of, rest, record, skips, first, Walk.Out{Walk.Cur{words, left, at}, None{}}},
        tree, pre)
    case 1n+(+fn) Walk.Shut{+record, +skips, +first, Walk.Past{Walk.Cur{words, +left, +at}, True{}}}:
      (pre, ({==}, {==}))
    case 1n+(+fn) Walk.Shut{+record, +skips, +first, Walk.Past{Walk.Cur{words, +left, +at}, False{}}}:
      +same = {pre : {words == Held.held(tree) : Array<U32>}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Shut{record, skips, first, Walk.Past{Walk.Cur{_, left, at}, False{}}},
          Walk.walk(1n+fn, Walk.Shut{record, skips, first, Walk.Past{Walk.Cur{_, left, at}, False{}}}))
      M.skipped_fields(tree, S.End{}, record, skips, first, left, at,
        Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
        Mem.skip_member(skips, first, tree, left, at, record, V.JNil{}, []),
        more => pairs => Mem.skip_member(skips, first, tree, left, at, record, pairs, more),
        e => later => skip_stops(skips, record, first, tree, left, at, e, later),
        e => M.went_skips(skips, record, first, left, at, Held.held(tree), e), {==}, {==}, {==},
        Walk.walk(fn, Walk.Shutting{record, skips, Walk.skip.member(skips, record, first,
          Walk.Cur{Held.held(tree), left, at})}),
        shut_claim(tree, record, skips, first, Walk.skip.member(skips, record, first,
          Walk.Cur{Held.held(tree), left, at}), Walk.walk(fn,
          Walk.Shutting{record, skips, Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at})}),
          follows(fn, Walk.Shutting{record, skips, Walk.skip.member(skips, record, first,
            Walk.Cur{Held.held(tree), left, at})}, tree,
            shutting_pre(tree, record, skips, first, left, at,
              Walk.skip.member(skips, record, first, Walk.Cur{Held.held(tree), left, at}),
              Mem.skip_member(skips, first, tree, left, at, record, V.JNil{}, [])))))
    case 1n+(+fn) Walk.Shutting{+record, +skips, Walk.Skipped{Walk.Cur{words, +left, +at}, True{}}}:
      +same = {pre : {words == Held.held(tree) : Array<U32>}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Shutting{record, skips, Walk.Skipped{Walk.Cur{_, left, at}, True{}}},
          Walk.walk(1n+fn, Walk.Shutting{record, skips, Walk.Skipped{Walk.Cur{_, left, at}, True{}}}))
      shutting_yes(tree, record, skips, left, at, Walk.walk(fn,
        Walk.Fields{S.End{}, record, skips, False{}, Walk.Cur{Held.held(tree), left, at}}),
        follows(fn, Walk.Fields{S.End{}, record, skips, False{}, Walk.Cur{Held.held(tree), left, at}}, tree,
          ({==}, ({==}, ({==}, {==})))))
    case 1n+(+fn) Walk.Shutting{+record, +skips, Walk.Skipped{Walk.Cur{words, +left, +at}, False{}}}:
      (pre, Unit{})
    case 1n+(+fn) Walk.Again{+shape, +skips, +left, +at, Walk.Out{Walk.Cur{words, +l1, +a1}, Some{+x}}}:
      (same, _) = pre
      (same, ({==}, ({==}, {==})))
    case 1n+(+fn) Walk.Again{+shape, +skips, +left, +at, Walk.Out{Walk.Cur{words, +l1, +a1}, None{}}}:
      (same, (proper0, record0)) = pre
      +proper = {proper0 : {Declared.proper(shape) == True{} : Bool}}
      +record = {record0 : {Declared.is_record(shape) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Again{shape, skips, left, at, Walk.Out{Walk.Cur{_, l1, a1}, None{}}},
          Walk.walk(1n+fn, Walk.Again{shape, skips, left, at, Walk.Out{Walk.Cur{_, l1, a1}, None{}}}))
      A.again_none(tree, shape, skips, left, at, Walk.again(a1, l1, Walk.Cur{Held.held(tree), left, at}),
        A.again_back(tree, U32.is_eq(a1, 4294967295), l1, left, at),
        Walk.walk(fn, Walk.Anew{shape, skips, Walk.again(a1, l1, Walk.Cur{Held.held(tree), left, at})}),
        follows(fn, Walk.Anew{shape, skips, Walk.again(a1, l1, Walk.Cur{Held.held(tree), left, at})}, tree,
          A.anew_pre(tree, shape, skips, left, at, Walk.again(a1, l1, Walk.Cur{Held.held(tree), left, at}),
            A.again_back(tree, U32.is_eq(a1, 4294967295), l1, left, at),
            proper, record)))
    case 1n+(+fn) Walk.Anew{+shape, +skips,
      Walk.Past{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper0, record0)) = pre
      +proper = {proper0 : {Declared.proper(shape) == True{} : Bool}}
      +record = {record0 : {Declared.is_record(shape) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Anew{shape, skips, Walk.Past{Walk.Cur{_, left, at}, True{}}},
          Walk.walk(1n+fn, Walk.Anew{shape, skips, Walk.Past{Walk.Cur{_, left, at}, True{}}}))
      A.anew_done(tree, shape, skips, left, at, Walk.walk(fn,
        Walk.Pick{shape, skips, True{}, Walk.unread(shape), Walk.token(Walk.Cur{Held.held(tree), left, at}, 4)}),
        A.pick_on(tree, shape, skips, True{}, Walk.unread(shape), left, at,
          Walk.walk(fn, Walk.Pick{shape, skips, True{}, Walk.unread(shape),
          Walk.token(Walk.Cur{Held.held(tree), left, at}, 4)}),
          follows(fn, Walk.Pick{shape, skips, True{}, Walk.unread(shape),
            Walk.token(Walk.Cur{Held.held(tree), left, at}, 4)}, tree,
            A.pick_pre(tree, shape, skips, True{}, Walk.unread(shape),
              Walk.token(Walk.Cur{Held.held(tree), left, at}, 4),
              A.token_words(tree, left, at, Mem.obj_top(True{}, V.JNil{}), [], 4,
                Walk.token(Walk.Cur{Held.held(tree), left, at}, 4),
                R.token_ok(tree, left, at, Mem.obj_top(True{}, V.JNil{}), [], 4, {==})),
              proper, record))))
    case 1n+(+fn) Walk.Anew{+shape, +skips,
      Walk.Past{Walk.Cur{words, +left, +at}, False{}}}:
      M.lost_claim(Walk.Anew{shape, skips, Walk.Past{Walk.Cur{words, left, at}, False{}}},
        tree, pre)
    case 1n+(+fn) Walk.Pick{+shape, +skips, +first, +slots, Walk.Past{Walk.Cur{words, +left, +at}, True{}}}:
      (same, _) = pre
      A.pick_done(tree, shape, skips, first, slots, left, at, words, same, Walk.finish(shape, slots), {==})
    case 1n+(+fn) Walk.Pick{+shape, +skips, +first, +slots, Walk.Past{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (proper0, record0)) = pre
      +proper = {proper0 : {Declared.proper(shape) == True{} : Bool}}
      +record = {record0 : {Declared.is_record(shape) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Pick{shape, skips, first, slots, Walk.Past{Walk.Cur{_, left, at}, False{}}},
          Walk.walk(1n+fn, Walk.Pick{shape, skips, first, slots, Walk.Past{Walk.Cur{_, left, at}, False{}}}))
      A.pick_more(tree, shape, skips, first, slots, left, at,
        Walk.member.open(first, Walk.Cur{Held.held(tree), left, at}),
        more => pairs => A.opening(first, tree, left, at, more, pairs),
        e => later => A.opening_stops(first, tree, left, at, e, later),
        Walk.walk(fn, Walk.Put{shape, slots, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at})}),
        follows(fn, Walk.Put{shape, slots, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at})}, tree,
          A.put_pre(tree, shape, slots, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at}),
            A.open_words(tree, first, left, at, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at}),
              A.opening(first, tree, left, at, [], V.JNil{})), proper)),
        Walk.walk(fn, Walk.Picked{shape, skips, first, slots, left, at,
          Walk.walk(fn, Walk.Put{shape, slots, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at})})}),
        follows(fn, Walk.Picked{shape, skips, first, slots, left, at,
          Walk.walk(fn, Walk.Put{shape, slots, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at})})}, tree,
          A.picked_pre(tree, shape, skips, first, slots, left, at,
            Walk.walk(fn, Walk.Put{shape, slots, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at})}),
            A.put_words(tree, shape, slots, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at}),
              Walk.walk(fn, Walk.Put{shape, slots, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at})}),
              follows(fn, Walk.Put{shape, slots, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at})}, tree,
                A.put_pre(tree, shape, slots, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at}),
            A.open_words(tree, first, left, at, Walk.member.open(first, Walk.Cur{Held.held(tree), left, at}),
              A.opening(first, tree, left, at, [], V.JNil{})), proper))),
            proper, record)))
    case 1n+(+fn) Walk.Picked{+shape, +skips, +first, +slots, +left, +at,
      Walk.Out{Walk.Cur{words, +l1, +a1}, Some{+filled}}}:
      (same, (proper0, record0)) = pre
      +proper = {proper0 : {Declared.proper(shape) == True{} : Bool}}
      +record = {record0 : {Declared.is_record(shape) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Picked{shape, skips, first, slots, left, at, Walk.Out{Walk.Cur{_, l1, a1}, Some{filled}}},
          Walk.walk(1n+fn, Walk.Picked{shape, skips, first, slots, left, at,
            Walk.Out{Walk.Cur{_, l1, a1}, Some{filled}}}))
      A.pick_on(tree, shape, skips, False{}, filled, l1, a1,
        Walk.walk(fn, Walk.Pick{shape, skips, False{}, filled, Walk.token(Walk.Cur{Held.held(tree), l1, a1}, 4)}),
          follows(fn, Walk.Pick{shape, skips, False{}, filled, Walk.token(Walk.Cur{Held.held(tree), l1, a1}, 4)}, tree,
            A.pick_pre(tree, shape, skips, False{}, filled, Walk.token(Walk.Cur{Held.held(tree), l1, a1}, 4),
              A.token_words(tree, l1, a1, Mem.obj_top(False{}, V.JNil{}), [], 4,
                Walk.token(Walk.Cur{Held.held(tree), l1, a1}, 4),
                R.token_ok(tree, l1, a1, Mem.obj_top(False{}, V.JNil{}), [], 4, {==})),
              proper, record)))
    case 1n+(+fn) Walk.Picked{+shape, +skips, +first, +slots, +left, +at, Walk.Out{Walk.Cur{words, +l1, +a1}, None{}}}:
      (same, (proper0, record0)) = pre
      +proper = {proper0 : {Declared.proper(shape) == True{} : Bool}}
      +record = {record0 : {Declared.is_record(shape) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Picked{shape, skips, first, slots, left, at, Walk.Out{Walk.Cur{_, l1, a1}, None{}}},
          Walk.walk(1n+fn, Walk.Picked{shape, skips, first, slots, left, at, Walk.Out{Walk.Cur{_, l1, a1}, None{}}}))
      A.passed_join(tree, shape, skips, first, slots, left, at,
        Walk.skip.member(skips, shape, first, Walk.Cur{Held.held(tree), left, at}),
        more => pairs => Mem.skip_member(skips, first, tree, left, at, shape, pairs, more),
        e => later => skip_stops(skips, shape, first, tree, left, at, e, later),
        e => M.went_skips(skips, shape, first, left, at, Held.held(tree), e),
        Walk.walk(fn, Walk.Passed{shape, skips, slots,
          Walk.skip.member(skips, shape, first, Walk.Cur{Held.held(tree), left, at})}),
        follows(fn, Walk.Passed{shape, skips, slots,
          Walk.skip.member(skips, shape, first, Walk.Cur{Held.held(tree), left, at})}, tree,
          A.passed_pre(tree, shape, skips, first, slots, left, at,
            Walk.skip.member(skips, shape, first, Walk.Cur{Held.held(tree), left, at}),
            Mem.skip_member(skips, first, tree, left, at, shape, V.JNil{}, []), proper, record)))
    case 1n+(+fn) Walk.Passed{+shape, +skips, +slots, Walk.Skipped{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper0, record0)) = pre
      +proper = {proper0 : {Declared.proper(shape) == True{} : Bool}}
      +record = {record0 : {Declared.is_record(shape) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Passed{shape, skips, slots, Walk.Skipped{Walk.Cur{_, left, at}, True{}}},
          Walk.walk(1n+fn, Walk.Passed{shape, skips, slots, Walk.Skipped{Walk.Cur{_, left, at}, True{}}}))
      A.passed_on(tree, shape, skips, slots, left, at, Walk.walk(fn,
        Walk.Pick{shape, skips, False{}, slots, Walk.token(Walk.Cur{Held.held(tree), left, at}, 4)}),
        A.pick_on(tree, shape, skips, False{}, slots, left, at,
          Walk.walk(fn, Walk.Pick{shape, skips, False{}, slots, Walk.token(Walk.Cur{Held.held(tree), left, at}, 4)}),
          follows(fn, Walk.Pick{shape, skips, False{}, slots, Walk.token(Walk.Cur{Held.held(tree), left, at}, 4)}, tree,
            A.pick_pre(tree, shape, skips, False{}, slots, Walk.token(Walk.Cur{Held.held(tree), left, at}, 4),
              A.token_words(tree, left, at, Mem.obj_top(False{}, V.JNil{}), [], 4,
                Walk.token(Walk.Cur{Held.held(tree), left, at}, 4),
                R.token_ok(tree, left, at, Mem.obj_top(False{}, V.JNil{}), [], 4, {==})),
              proper, record))))
    case 1n+(+fn) Walk.Passed{+shape, +skips, +slots, Walk.Skipped{Walk.Cur{words, +left, +at}, False{}}}:
      M.lost_claim(Walk.Passed{shape, skips, slots, Walk.Skipped{Walk.Cur{words, left, at}, False{}}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Row{+name, +says, +presence, +of, +rest},
      Tuple{None{}, +others}, Walk.Past{Walk.Cur{words, +left, +at}, True{}}}:
      (same, proper0) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, presence, of, rest}) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Put{S.Row{name, says, presence, of, rest}, Tuple{None{}, others},
          Walk.Past{Walk.Cur{_, left, at}, True{}}},
          Walk.walk(1n+fn, Walk.Put{S.Row{name, says, presence, of, rest}, Tuple{None{}, others},
          Walk.Past{Walk.Cur{_, left, at}, True{}}}))
      A.put_try(tree, name, says, presence, of, rest, others, left, at, Sh.later_free(name, of, rest, proper),
        Walk.slot.try(Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}, name),
        more => pairs => A.slot_try(tree, left, at, name, pairs, more),
        Walk.walk(fn, Walk.Hit{presence, of, rest, others,
          Walk.slot.try(Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}, name)}),
        follows(fn, Walk.Hit{presence, of, rest, others,
          Walk.slot.try(Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}, name)}, tree,
          A.hit_pre(tree, presence, of, rest, others,
            Walk.slot.try(Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}, name),
            A.try_words(tree, left, at, name, T.opened(Mem.key_top(V.JNil{}), []), V.JNil{}, [],
              Walk.slot.try(Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}, name),
                A.slot_try(tree, left, at, name, V.JNil{}, [])),
            Sh.proper_of(name, of, rest, proper), Sh.proper_rest(name, of, rest, proper))))
    case 1n+(+fn) Walk.Put{S.Row{+name, +says, +presence, +of, +rest},
      Tuple{None{}, +others}, Walk.Past{Walk.Cur{words, +left, +at}, False{}}}:
      M.lost_claim(Walk.Put{S.Row{name, says, presence, of, rest}, Tuple{None{}, others},
        Walk.Past{Walk.Cur{words, left, at}, False{}}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Row{+name, +says, +presence, +of, +rest},
      Tuple{Some{+x}, +others}, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      (same, proper0) = pre
      +proper = {proper0 : {Declared.proper(S.Row{name, says, presence, of, rest}) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Put{S.Row{name, says, presence, of, rest}, Tuple{Some{x}, others},
          Walk.Past{Walk.Cur{_, left, at}, ok}},
          Walk.walk(1n+fn, Walk.Put{S.Row{name, says, presence, of, rest}, Tuple{Some{x}, others},
          Walk.Past{Walk.Cur{_, left, at}, ok}}))
      A.put_filled(tree, name, says, presence, of, rest, x, others, left, at, ok,
        Sh.later_free(name, of, rest, proper), Walk.walk(fn,
          Walk.Put{rest, others, Walk.Past{Walk.Cur{Held.held(tree), left, at}, ok}}),
        follows(fn, Walk.Put{rest, others, Walk.Past{Walk.Cur{Held.held(tree), left, at}, ok}}, tree,
          ({==}, Sh.proper_rest(name, of, rest, proper))))
    case 1n+(+fn) Walk.Put{S.End{}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.End{}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Str{}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Str{}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.One{+nameds}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.One{nameds}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Formed{+form}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Formed{form}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Whole{+low, +high}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Whole{low, high}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Signed{+low, +high}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Signed{low, high}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Dec{}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Dec{}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Flag{}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Flag{}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Many{+of}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Many{of}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Opt{+of}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Opt{of}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Named{+named, +of}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Named{named, of}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Strict{+of}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Strict{of}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Obj{}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Obj{}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Dict{+of}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Dict{of}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Put{S.Any{}, +slots, Walk.Past{Walk.Cur{words, +left, +at}, +ok}}:
      M.lost_claim(Walk.Put{S.Any{}, slots, Walk.Past{Walk.Cur{words, left, at}, ok}},
        tree, pre)
    case 1n+(+fn) Walk.Hit{S.Needed{}, +of, +rest, +others, Walk.Try{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper0, _)) = pre
      +proper = {proper0 : {Declared.proper(of) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Hit{S.Needed{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, True{}}},
          Walk.walk(1n+fn, Walk.Hit{S.Needed{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, True{}}}))
      A.hit_yes(tree, S.Needed{}, of, rest, others, left, at,
        Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
        A.value_needed(tree, of, left, at, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
          follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper))))
    case 1n+(+fn) Walk.Hit{S.Optional{}, +of, +rest, +others, Walk.Try{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper0, _)) = pre
      +proper = {proper0 : {Declared.proper(of) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Hit{S.Optional{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, True{}}},
          Walk.walk(1n+fn, Walk.Hit{S.Optional{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, True{}}}))
      %Equal.sym(Walk.Out<Maybe<&2, S.Of(of)>>, Walk.walk(fn,
        Walk.Opted{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}),
          M.cleared.out(of, Walk.walk(fn, Walk.Null{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))})),
          opted_same(fn, of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at})))) :
        M.Claim(tree, Walk.Hit{S.Optional{}, of, rest, others, Walk.Try{Walk.Cur{Held.held(tree), left, at}, True{}}},
          Walk.stored(Maybe<&2, S.Of(of)>, Walk.Slots(rest), _, others))
      A.hit_yes(tree, S.Optional{}, of, rest, others, left, at,
        M.cleared.out(of, Walk.walk(fn, Walk.Null{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))})),
        A.value_optional(tree, of, left, at, Walk.walk(fn, Walk.Null{of,
          Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}),
          opt_seen(tree, of, left, at, Walk.next(Walk.Cur{Held.held(tree), left, at}),
            R.next_blanked(tree, left, at, Read.Start{}, []), top => more => R.next_blanked(tree, left, at, top, more),
            Mem.rested(tree, left, at), Walk.walk(fn, Walk.Null{of,
              Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}),
            follows(fn, Walk.Null{of, Walk.perhaps(Walk.next(Walk.Cur{Held.held(tree), left, at}))}, tree,
              null_pre(tree, of, proper, left, at, Walk.next(Walk.Cur{Held.held(tree), left, at}),
                R.next_blanked(tree, left, at, Read.Start{}, []), Mem.rested(tree, left, at))))))
    case 1n+(+fn) Walk.Hit{S.Omittable{}, +of, +rest, +others, Walk.Try{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper0, _)) = pre
      +proper = {proper0 : {Declared.proper(of) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Hit{S.Omittable{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, True{}}},
          Walk.walk(1n+fn, Walk.Hit{S.Omittable{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, True{}}}))
      A.hit_yes(tree, S.Omittable{}, of, rest, others, left, at,
        Walk.just(S.Of(of), Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}})),
        A.value_omittable(tree, of, left, at, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
          follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper))))
    case 1n+(+fn) Walk.Hit{S.Or{+value}, +of, +rest, +others, Walk.Try{Walk.Cur{words, +left, +at}, True{}}}:
      (same, (proper0, _)) = pre
      +proper = {proper0 : {Declared.proper(of) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Hit{S.Or{value}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, True{}}},
          Walk.walk(1n+fn, Walk.Hit{S.Or{value}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, True{}}}))
      A.hit_yes(tree, S.Or{value}, of, rest, others, left, at,
        Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
        A.value_or(tree, value, of, left, at, Walk.walk(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}),
          follows(fn, Walk.Val{of, Walk.Cur{Held.held(tree), left, at}}, tree, ({==}, proper))))
    case 1n+(+fn) Walk.Hit{S.Needed{}, +of, +rest, +others, Walk.Try{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (_, proper0)) = pre
      +proper = {proper0 : {Declared.proper(rest) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Hit{S.Needed{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, False{}}},
          Walk.walk(1n+fn, Walk.Hit{S.Needed{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, False{}}}))
      A.hit_no(tree, S.Needed{}, of, rest, others, left, at,
        Walk.walk(fn, Walk.Put{rest, others, Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}}),
        follows(fn, Walk.Put{rest, others, Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}}, tree,
          ({==}, proper)))
    case 1n+(+fn) Walk.Hit{S.Optional{}, +of, +rest, +others, Walk.Try{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (_, proper0)) = pre
      +proper = {proper0 : {Declared.proper(rest) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Hit{S.Optional{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, False{}}},
          Walk.walk(1n+fn, Walk.Hit{S.Optional{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, False{}}}))
      A.hit_no(tree, S.Optional{}, of, rest, others, left, at,
        Walk.walk(fn, Walk.Put{rest, others, Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}}),
        follows(fn, Walk.Put{rest, others, Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}}, tree,
          ({==}, proper)))
    case 1n+(+fn) Walk.Hit{S.Omittable{}, +of, +rest, +others, Walk.Try{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (_, proper0)) = pre
      +proper = {proper0 : {Declared.proper(rest) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Hit{S.Omittable{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, False{}}},
          Walk.walk(1n+fn, Walk.Hit{S.Omittable{}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, False{}}}))
      A.hit_no(tree, S.Omittable{}, of, rest, others, left, at,
        Walk.walk(fn, Walk.Put{rest, others, Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}}),
        follows(fn, Walk.Put{rest, others, Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}}, tree,
          ({==}, proper)))
    case 1n+(+fn) Walk.Hit{S.Or{+value}, +of, +rest, +others, Walk.Try{Walk.Cur{words, +left, +at}, False{}}}:
      (same, (_, proper0)) = pre
      +proper = {proper0 : {Declared.proper(rest) == True{} : Bool}}
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        M.Claim(tree, Walk.Hit{S.Or{value}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, False{}}},
          Walk.walk(1n+fn, Walk.Hit{S.Or{value}, of, rest, others, Walk.Try{Walk.Cur{_, left, at}, False{}}}))
      A.hit_no(tree, S.Or{value}, of, rest, others, left, at,
        Walk.walk(fn, Walk.Put{rest, others, Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}}),
        follows(fn, Walk.Put{rest, others, Walk.Past{Walk.Cur{Held.held(tree), left, at}, True{}}}, tree,
          ({==}, proper)))
