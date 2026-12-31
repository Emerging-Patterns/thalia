# What a record's fields hold when its members come in another order, and what
# that says of the reading of its value: the lemmas on values and shapes alone.
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import ../../check.bend as Check
import ../../declared.bend as Declared
import ../../quick.bend as Quick
import ../../shape.bend as S
import ../../walk.bend as Walk
import ../../facts/bools.bend as Bools
import ../../facts/text.bend as Text
import ./shapes.bend as Sh

# the fields' values stand for what was read before (a filled slot) and for
# these members (an empty one)
def Picked(  # noqa: L001,S010
  shape: S.Shape,
  value: S.Of(shape),
  slots: Walk.Slots(shape),
  +ms: List<&2, Sh.Mem>,
  +record: S.Shape
) -> Type:
  match shape value slots:
    case S.Row{+name, _, +presence, +of, +rest} Tuple{h, after} Tuple{slot, others}:
      match slot:
        case Some{x}:
          {h == x : S.Held(presence, S.Of(of))} & {Sh.free(ms, name) == True{} : Bool} &
            Picked(rest, after, others, ms, record)
        case None{}:
          {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of),
            Check.member.in(Sh.chain(ms), name)), of)) == Some{h} : Maybe<&2, S.Held(presence, S.Of(of))>} &
            Picked(rest, after, others, Sh.drop(ms, name), record)
    case S.End{} _ _:
      {Quick.spent(Value.JObj{Sh.chain(ms)}, record) == True{} : Bool}
    case S.Str{} _ _:
      Empty
    case S.One{_} _ _:
      Empty
    case S.Formed{_} _ _:
      Empty
    case S.Whole{_, _} _ _:
      Empty
    case S.Signed{_, _} _ _:
      Empty
    case S.Dec{} _ _:
      Empty
    case S.Flag{} _ _:
      Empty
    case S.Many{_} _ _:
      Empty
    case S.Opt{_} _ _:
      Empty
    case S.Named{_, _} _ _:
      Empty
    case S.Strict{_} _ _:
      Empty
    case S.Dict{_} _ _:
      Empty
    case S.Obj{} _ _:
      Empty
    case S.Any{} _ _:
      Empty

# the names of the fields with an empty slot
def unfilled(shape: S.Shape, slots: Walk.Slots(shape)) -> List<&2, String>:  # noqa: L001 only proofs read it
  match shape slots:
    case S.Row{name, _, _, _, rest} Tuple{slot, others}:
      match slot:
        case Some{_}:
          unfilled(rest, others)
        case None{}:
          name <> unfilled(rest, others)
    case S.End{} _:
      []
    case S.Str{} _:
      []
    case S.One{_} _:
      []
    case S.Formed{_} _:
      []
    case S.Whole{_, _} _:
      []
    case S.Signed{_, _} _:
      []
    case S.Dec{} _:
      []
    case S.Flag{} _:
      []
    case S.Many{_} _:
      []
    case S.Opt{_} _:
      []
    case S.Named{_, _} _:
      []
    case S.Strict{_} _:
      []
    case S.Dict{_} _:
      []
    case S.Obj{} _:
      []
    case S.Any{} _:
      []

# nothing is read, so every name is one to come
def unfilled_unread(
  shape: S.Shape
) -> {unfilled(shape, Walk.unread(shape)) == Declared.names(shape) : List<&2, String>}:
  match shape:
    case S.Row{+name, _, _, _, +rest}:
      Equal.cong(List<&2, String>, List<&2, String>, l => name <> l, unfilled(rest, Walk.unread(rest)),
        Declared.names(rest), unfilled_unread(rest))
    case S.End{}:
      {==}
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

# whether there is something
def some(-A: Data, got: Maybe<&2, A>) -> Bool:  # noqa: L001 only proofs read it
  match got:
    case Some{_}:
      True{}
    case None{}:
      False{}

# nothing is not something
def none_some(-A: Data, +value: A, e: {None{} == Some{value} : Maybe<&2, A>}) -> Empty:  # noqa: L001
  Bools.impossible(Equal.cong(Maybe<&2, A>, Bool, m => some(A, m), None{}, Some{value}, e))

# what is in something
def get(-A: Data, +other: A, got: Maybe<&2, A>) -> A:  # noqa: L001 only proofs read it
  match got:
    case Some{value}:
      value
    case None{}:
      other

# two somethings are of the same
def same(-A: Data, +one: A, +two: A, e: {Some{one} == Some{two} : Maybe<&2, A>}) -> {one == two : A}:
  Equal.cong(Maybe<&2, A>, A, m => get(A, one, m), Some{one}, Some{two}, e)

# the first of two
def first_of(-A: Data, -B: Data, pair: Sigma<&2, &2, A, _ => B>) -> A:  # noqa: L001 only proofs read it
  match pair:
    case Tuple{one, _}:
      one

# the second of two
def second_of(-A: Data, -B: Data, pair: Sigma<&2, &2, A, _ => B>) -> B:  # noqa: L001 only proofs read it
  match pair:
    case Tuple{_, two}:
      two

# two values that are both there are each there
def both_some(
  -A: Data,
  -B: Data,
  one: Maybe<&2, A>,
  two: Maybe<&2, B>,
  +x: A,
  +y: B,
  e: {Walk.both(A, B, one, two) == Some{(x, y)} : Maybe<&2, Sigma<&2, &2, A, _ => B>>}
) -> {one == Some{x} : Maybe<&2, A>} & {two == Some{y} : Maybe<&2, B>}:
  match one two:
    case Some{+a} Some{+b}:
      +pair = {same(Sigma<&2, &2, A, _ => B>, (a, b), (x, y), e) : {(a, b) == (x, y) : Sigma<&2, &2, A, _ => B>}}
      (Equal.cong(Sigma<&2, &2, A, _ => B>, Maybe<&2, A>, p => Some{first_of(A, B, p)}, (a, b), (x, y), pair),
        Equal.cong(Sigma<&2, &2, A, _ => B>, Maybe<&2, B>, p => Some{second_of(A, B, p)}, (a, b), (x, y), pair))
    case Some{_} None{}:
      Empty.absurd({one == Some{x} : Maybe<&2, A>} & {two == Some{y} : Maybe<&2, B>},
        none_some(Sigma<&2, &2, A, _ => B>, (x, y), e))
    case None{} _:
      Empty.absurd({one == Some{x} : Maybe<&2, A>} & {two == Some{y} : Maybe<&2, B>},
        none_some(Sigma<&2, &2, A, _ => B>, (x, y), e))

# what stands for a field with no member is what its reading takes of none
def absent_held(
  presence: S.Presence,
  +of: S.Shape,
  +h: S.Held(presence, S.Of(of)),
  e: {Walk.absent(presence, of) == Some{h} : Maybe<&2, S.Held(presence, S.Of(of))>}
) -> {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), None{}), of))
  == Some{h} : Maybe<&2, S.Held(presence, S.Of(of))>}:
  match presence:
    case S.Optional{}:
      %Equal.sym(List<&2, Value.Json>, Quick.given(S.sent(S.Optional{}, of), None{}), [],
        Sh.nil_given(S.nullable(of))) :
        {Quick.perhaps(S.Of(of), Quick.read.turns(of, _, of)) == Some{h} : Maybe<&2, Maybe<&2, S.Of(of)>>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, [], of), Some{[]}, Sh.turns_nil(of, of)) :
        {Quick.perhaps(S.Of(of), _) == Some{h} : Maybe<&2, Maybe<&2, S.Of(of)>>}
      e
    case S.Omittable{}:
      %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, [], of), Some{[]}, Sh.turns_nil(of, of)) :
        {Quick.perhaps(S.Of(of), _) == Some{h} : Maybe<&2, Maybe<&2, S.Of(of)>>}
      e
    case S.Needed{}:
      Empty.absurd({Quick.first(S.Of(of), Quick.read.turns(of, [], of)) == Some{h} : Maybe<&2, S.Of(of)>},
        none_some(S.Of(of), h, e))
    case S.Or{+value}:
      e

# the two halves of a record's end, each as the lemma on it needs it
def finish_row(  # noqa: L001,S009 only proofs read it
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  slot: Maybe<&2, S.Held(presence, S.Of(of))>,
  others: Walk.Slots(rest),
  +record: S.Shape,
  +h: S.Held(presence, S.Of(of)),
  +after: S.Of(rest),
  parts: {Walk.filled(presence, of, slot) == Some{h} : Maybe<&2, S.Held(presence, S.Of(of))>} &  # noqa: S003
    {Walk.finish(rest, others) == Some{after} : Maybe<&2, S.Of(rest)>},
  later: @e: {Walk.finish(rest, others) == Some{after} : Maybe<&2, S.Of(rest)>} ->
    Picked(rest, after, others, [], record)
) -> Picked(S.Row{name, says, presence, of, rest}, (h, after), (slot, others), [], record):
  match slot:
    case Some{+x}:
      (one, two) = parts
      (Equal.sym(S.Held(presence, S.Of(of)), x, h, same(S.Held(presence, S.Of(of)), x, h, one)), ({==}, later(two)))
    case None{}:
      (one, two) = parts
      (absent_held(presence, of, h, one), later(two))

# a filled slot, or what stands for an empty one, ends the record
def picked_finish(  # noqa: L001 only proofs read it
  shape: S.Shape,
  slots: Walk.Slots(shape),
  +record: S.Shape,
  +value: S.Of(shape),
  equal: {Walk.finish(shape, slots) == Some{value} : Maybe<&2, S.Of(shape)>}
) -> Picked(shape, value, slots, [], record):
  match shape slots value:
    case S.Row{+name, +says, +presence, +of, +rest} Tuple{+slot, +others} Tuple{+h, +after}:
      finish_row(name, says, presence, of, rest, slot, others, record, h, after,
        both_some(S.Held(presence, S.Of(of)), S.Of(rest), Walk.filled(presence, of, slot), Walk.finish(rest, others),
          h, after, equal),
        two => picked_finish(rest, others, record, after, two))
    case S.End{} _ _:
      {==}
    case S.Str{} _ +v:
      none_some(S.Of(S.Str{}), v, equal)
    case S.One{+a} _ +v:
      none_some(S.Of(S.One{a}), v, equal)
    case S.Formed{+form} _ +v:
      none_some(S.Of(S.Formed{form}), v, equal)
    case S.Whole{+a, +b} _ +v:
      none_some(S.Of(S.Whole{a, b}), v, equal)
    case S.Signed{+a, +b} _ +v:
      none_some(S.Of(S.Signed{a, b}), v, equal)
    case S.Dec{} _ +v:
      none_some(S.Of(S.Dec{}), v, equal)
    case S.Flag{} _ +v:
      none_some(S.Of(S.Flag{}), v, equal)
    case S.Many{+a} _ +v:
      none_some(S.Of(S.Many{a}), v, equal)
    case S.Opt{+a} _ +v:
      none_some(S.Of(S.Opt{a}), v, equal)
    case S.Named{+a, +b} _ +v:
      none_some(S.Of(S.Named{a, b}), v, equal)
    case S.Strict{+b} _ +v:
      none_some(S.Of(S.Strict{b}), v, equal)
    case S.Dict{+b} _ +v:
      none_some(S.Of(S.Dict{b}), v, equal)
    case S.Obj{} _ +v:
      none_some(S.Of(S.Obj{}), v, equal)
    case S.Any{} _ +v:
      none_some(S.Of(S.Any{}), v, equal)

# the next member has the field's name: the slot it filled says of these members
# what the slots after it say of the others
def pick_here(
  +name: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  others: Walk.Slots(rest),
  +json: Value.Json,
  +ms: List<&2, Sh.Mem>,
  +record: S.Shape,
  +x: S.Held(presence, S.Of(of)),
  +after: S.Of(rest),
  holds: {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of),  # noqa: S003
    Some{json}), of))
    == Some{x} : Maybe<&2, S.Held(presence, S.Of(of))>},
  later: Picked(rest, after, others, ms, record)
) -> {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of),
  Check.member.in(Sh.chain(Sh.Mem{name, json} <> ms), name)), of)) == Some{x} : Maybe<&2, S.Held(presence, S.Of(of))>} &
    Picked(rest, after, others, Sh.drop(Sh.Mem{name, json} <> ms, name), record):
  %Equal.sym(Bool, Value.find.eq(name, name), True{}, Sh.find_same(name)) :
    {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of),
      Check.member.on(_, json, _u => Check.member.in(Sh.chain(ms), name))), of)) == Some{x}
        : Maybe<&2, S.Held(presence, S.Of(of))>} &
      Picked(rest, after, others, Sh.drop.on(_, Sh.Mem{name, json}, ms, Sh.drop(ms, name)), record)
  (holds, later)

# a member of another name leaves an empty slot's reading as it was
def pick_pass(
  +name: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  others: Walk.Slots(rest),
  +key: String,
  +json: Value.Json,
  +ms: List<&2, Sh.Mem>,
  +record: S.Shape,
  +h: S.Held(presence, S.Of(of)),
  +after: S.Of(rest),
  +no: {Value.find.eq(key, name) == False{} : Bool},
  holds: {Quick.held(presence, S.Of(of), Quick.read.turns(of,  # noqa: S003 a premise over one line
    Quick.given(S.sent(presence, of), Check.member.in(Sh.chain(ms), name)), of)) == Some{h} : Maybe<&2,
    S.Held(presence, S.Of(of))>},
  later: Picked(rest, after, others, Sh.Mem{key, json} <> Sh.drop(ms, name), record)
) -> {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of),
  Check.member.in(Sh.chain(Sh.Mem{key, json} <> ms), name)), of)) == Some{h} : Maybe<&2, S.Held(presence, S.Of(of))>} &
    Picked(rest, after, others, Sh.drop(Sh.Mem{key, json} <> ms, name), record):
  %Equal.sym(Bool, Value.find.eq(key, name), False{}, no) :
    {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of),
      Check.member.on(_, json, _u => Check.member.in(Sh.chain(ms), name))), of)) == Some{h}
        : Maybe<&2, S.Held(presence, S.Of(of))>} &
      Picked(rest, after, others, Sh.drop.on(_, Sh.Mem{key, json}, ms, Sh.drop(ms, name)), record)
  (holds, later)

# and leaves a filled slot's name free
def pass_free(
  +name: String,
  +key: String,
  +json: Value.Json,
  +ms: List<&2, Sh.Mem>,
  +no: {Value.find.eq(key, name) == False{} : Bool},
  free: {Sh.free(ms, name) == True{} : Bool}
) -> {Sh.free(Sh.Mem{key, json} <> ms, name) == True{} : Bool}:
  Bools.both(Bool.not(Value.find.eq(key, name)), Sh.free(ms, name), Sh.not_false(Value.find.eq(key, name), no), free)

# a member that no field of the record names changes nothing of the slots
def picked_skip(  # noqa: L001,S009,S010 only proofs read it
  shape: S.Shape,
  +value: S.Of(shape),
  slots: Walk.Slots(shape),
  +ms: List<&2, Sh.Mem>,
  +record: S.Shape,
  +key: String,
  +val: Value.Json,
  +unknown: {Declared.has(key, Declared.names(record)) == False{} : Bool},
  +named: {Sh.within(Declared.names(shape), Declared.names(record)) == True{} : Bool},
  got: Picked(shape, value, slots, ms, record)
) -> Picked(shape, value, slots, Sh.Mem{key, val} <> ms, record):
  match shape value slots:
    case S.Row{+name, _, +presence, +of, +rest} Tuple{+head, +after} Tuple{+slot, +others}:
      match slot:
        case Some{+x}:
          (eq, p) = got
          (free, others_) = p
          +all = {Declared.names(record) : List<&2, String>}
          +first = {Declared.has(name, all) : Bool}
          +later = {Sh.within(Declared.names(rest), all) : Bool}
          +no = {Sh.not_one(key, name, all, unknown, Bools.left(first, later, named))
            : {Value.find.eq(key, name) == False{} : Bool}}
          +more = {Bools.right(first, later, named) : {later == True{} : Bool}}
          (eq, (pass_free(name, key, val, ms, no, free),
            picked_skip(rest, after, others, ms, record, key, val, unknown, more, others_)))
        case None{}:
          (holds, others_) = got
          +all = {Declared.names(record) : List<&2, String>}
          +first = {Declared.has(name, all) : Bool}
          +later = {Sh.within(Declared.names(rest), all) : Bool}
          +no = {Sh.not_one(key, name, all, unknown, Bools.left(first, later, named))
            : {Value.find.eq(key, name) == False{} : Bool}}
          +more = {Bools.right(first, later, named) : {later == True{} : Bool}}
          pick_pass(name, presence, of, rest, others, key, val, ms, record, head, after, no, holds,
            picked_skip(rest, after, others, Sh.drop(ms, name), record, key, val, unknown, more, others_))
    case S.End{} _ _:
      +spent = {Equal.trans(Bool, Quick.untouched(Sh.chain(ms), Declared.names(record)),
          Quick.spent(Value.JObj{Sh.chain(ms)}, record), True{},
          Equal.sym(Bool, Quick.spent(Value.JObj{Sh.chain(ms)}, record),
            Quick.untouched(Sh.chain(ms), Declared.names(record)), Sh.spent_chain(ms, record)), got)
        : {Quick.untouched(Sh.chain(ms), Declared.names(record)) == True{} : Bool}}
      %Equal.sym(Bool, Quick.spent(Value.JObj{Sh.chain(Sh.Mem{key, val} <> ms)}, record),
          Quick.untouched(Sh.chain(Sh.Mem{key, val} <> ms), Declared.names(record)),
          Sh.spent_chain(Sh.Mem{key, val} <> ms, record)) :
        {_ == True{} : Bool}
      %Equal.sym(Bool, Declared.has(key, Declared.names(record)), False{}, unknown) :
        {Bool.and(Bool.not(_), Quick.untouched(Sh.chain(ms), Declared.names(record))) == True{} : Bool}
      spent
    case S.Str{} _ _:
      got
    case S.One{+a} _ _:
      got
    case S.Formed{+form} _ _:
      got
    case S.Whole{+a, +b} _ _:
      got
    case S.Signed{+a, +b} _ _:
      got
    case S.Dec{} _ _:
      got
    case S.Flag{} _ _:
      got
    case S.Many{+a} _ _:
      got
    case S.Opt{+a} _ _:
      got
    case S.Named{+a, +b} _ _:
      got
    case S.Strict{+b} _ _:
      got
    case S.Dict{+b} _ _:
      got
    case S.Obj{} _ _:
      got
    case S.Any{} _ _:
      got

# the reading in turn of a record takes what its slots stand for
def picked_reads(
  shape: S.Shape,
  +ms: List<&2, Sh.Mem>,
  +record: S.Shape,
  +value: S.Of(shape),
  got: Picked(shape, value, Walk.unread(shape), ms, record),
  +vs: List<&2, Value.Json>
) -> {Quick.read.turns(shape, Value.JObj{Sh.chain(ms)} <> vs, record)
  == Quick.cons(S.Of(shape), Some{value}, Quick.read.turns(shape, vs, record)) : Maybe<&2, List<&2, S.Of(shape)>>}:
  match shape value:
    case S.Row{+name, +says, +presence, +of, +rest} Tuple{+h, +after}:
      (holds, others) = got
      +left = {Sh.drop(ms, name) : List<&2, Sh.Mem>}
      +alone = {Equal.trans(Maybe<&2, List<&2, S.Of(rest)>>,
          Quick.read.turns(rest, [Value.JObj{Sh.chain(left)}], record),
          Quick.cons(S.Of(rest), Some{after}, Quick.read.turns(rest, [], record)), Some{[after]},
          picked_reads(rest, left, record, after, others, []),
          Equal.cong(Maybe<&2, List<&2, S.Of(rest)>>, Maybe<&2, List<&2, S.Of(rest)>>,
            g => Quick.cons(S.Of(rest), Some{after}, g), Quick.read.turns(rest, [], record), Some{[]},
            Sh.turns_nil(rest, record)))
        : {Quick.read.turns(rest, [Value.JObj{Sh.chain(left)}], record) == Some{[after]}
          : Maybe<&2, List<&2, S.Of(rest)>>}}
      Sh.reads_row(name, says, presence, of, rest, record, Check.member.in(Sh.chain(ms), name), Sh.chain(ms),
        Value.JObj{Sh.chain(left)}, h, after, Sh.turn_of(ms, name), holds, alone, vs)
    case S.End{} Unit{}:
      %Equal.sym(Bool, Quick.spent(Value.JObj{Sh.chain(ms)}, record), True{}, got) :
        {Quick.cons(Unit, Quick.when(Unit, _, Some{Unit{}}), Quick.read.turns(S.End{}, vs, record))
          == Quick.cons(Unit, Some{Unit{}}, Quick.read.turns(S.End{}, vs, record)) : Maybe<&2, List<&2, Unit>>}
      {==}
    case S.Str{} _:
      Empty.absurd({Quick.read.turns(S.Str{}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Str{}), Some{value}, Quick.read.turns(S.Str{}, vs, record)) : Maybe<&2, List<&2,
          S.Of(S.Str{})>>}, got)
    case S.One{+a} _:
      Empty.absurd({Quick.read.turns(S.One{a}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.One{a}), Some{value}, Quick.read.turns(S.One{a}, vs, record)) : Maybe<&2, List<&2,
          S.Of(S.One{a})>>}, got)
    case S.Formed{+form} _:
      Empty.absurd({Quick.read.turns(S.Formed{form}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Formed{form}), Some{value}, Quick.read.turns(S.Formed{form}, vs, record)) : Maybe<&2,
          List<&2,
          S.Of(S.Formed{form})>>}, got)
    case S.Whole{+a, +b} _:
      Empty.absurd({Quick.read.turns(S.Whole{a, b}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Whole{a, b}), Some{value}, Quick.read.turns(S.Whole{a, b}, vs, record)) : Maybe<&2,
          List<&2, S.Of(S.Whole{a, b})>>}, got)
    case S.Signed{+a, +b} _:
      Empty.absurd({Quick.read.turns(S.Signed{a, b}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Signed{a, b}), Some{value}, Quick.read.turns(S.Signed{a, b}, vs, record)) : Maybe<&2,
          List<&2, S.Of(S.Signed{a, b})>>}, got)
    case S.Dec{} _:
      Empty.absurd({Quick.read.turns(S.Dec{}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Dec{}), Some{value}, Quick.read.turns(S.Dec{}, vs, record)) : Maybe<&2, List<&2,
          S.Of(S.Dec{})>>}, got)
    case S.Flag{} _:
      Empty.absurd({Quick.read.turns(S.Flag{}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Flag{}), Some{value}, Quick.read.turns(S.Flag{}, vs, record)) : Maybe<&2, List<&2,
          S.Of(S.Flag{})>>}, got)
    case S.Many{+a} _:
      Empty.absurd({Quick.read.turns(S.Many{a}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Many{a}), Some{value}, Quick.read.turns(S.Many{a}, vs, record)) : Maybe<&2, List<&2,
          S.Of(S.Many{a})>>}, got)
    case S.Opt{+a} _:
      Empty.absurd({Quick.read.turns(S.Opt{a}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Opt{a}), Some{value}, Quick.read.turns(S.Opt{a}, vs, record)) : Maybe<&2, List<&2,
          S.Of(S.Opt{a})>>}, got)
    case S.Named{+a, +b} _:
      Empty.absurd({Quick.read.turns(S.Named{a, b}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Named{a, b}), Some{value}, Quick.read.turns(S.Named{a, b}, vs, record)) : Maybe<&2,
          List<&2, S.Of(S.Named{a, b})>>}, got)
    case S.Strict{+b} _:
      Empty.absurd({Quick.read.turns(S.Strict{b}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Strict{b}), Some{value}, Quick.read.turns(S.Strict{b}, vs, record)) : Maybe<&2,
          List<&2, S.Of(S.Strict{b})>>}, got)
    case S.Dict{+b} _:
      Empty.absurd({Quick.read.turns(S.Dict{b}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Dict{b}), Some{value}, Quick.read.turns(S.Dict{b}, vs, record)) : Maybe<&2,
          List<&2, S.Of(S.Dict{b})>>}, got)
    case S.Obj{} _:
      Empty.absurd({Quick.read.turns(S.Obj{}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Obj{}), Some{value}, Quick.read.turns(S.Obj{}, vs, record)) : Maybe<&2, List<&2,
          S.Of(S.Obj{})>>}, got)
    case S.Any{} _:
      Empty.absurd({Quick.read.turns(S.Any{}, Value.JObj{Sh.chain(ms)} <> vs, record)
        == Quick.cons(S.Of(S.Any{}), Some{value}, Quick.read.turns(S.Any{}, vs, record)) : Maybe<&2, List<&2,
          S.Of(S.Any{})>>}, got)
