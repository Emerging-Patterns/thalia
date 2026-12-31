# What a record's reading makes of the members a walk passed: the lemmas on
# values and shapes alone, no octets in them.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../../check.bend as Check
import ../../declared.bend as Declared
import ../../number.bend as N
import ../../quick.bend as Quick
import ../../shape.bend as S
import ../../facts/bools.bend as Bools
import ../../facts/text.bend as Text
import ../../facts/turns.bend as Turns
import ../defs/walked.bend as Walked
import ../../form.bend as Form

# --- an object's members, as a list ---

# a member of an object: its name and its value
type Mem is Data:  # noqa: L001 only proofs read it
  Mem{key: String, val: Value.Json}

# the pairs of an object with these members
def chain(ms: List<&2, Mem>) -> Value.Json:  # noqa: L001 only proofs read it
  match ms:
    case Nil{}:
      Value.JNil{}
    case Con{Mem{key, val}, more}:
      Value.JPair{key, val, chain(more)}

# the reader's pairs once these members came after `pairs`, the last first
def push(ms: List<&2, Mem>, pairs: Value.Json) -> Value.Json:  # noqa: L001 only proofs read it
  match ms:
    case Nil{}:
      pairs
    case Con{Mem{key, val}, more}:
      push(more, Value.JPair{key, val, pairs})

# the cells of an array with these items
def cells(js: List<&2, Value.Json>) -> Value.Json:  # noqa: L001 only proofs read it
  match js:
    case Nil{}:
      Value.JNil{}
    case Con{j, more}:
      Value.JCons{j, cells(more)}

# the reader's cells once these items came after `before`, the last first
def stack(js: List<&2, Value.Json>, before: Value.Json) -> Value.Json:  # noqa: L001 only proofs read it
  match js:
    case Nil{}:
      before
    case Con{j, more}:
      stack(more, Value.JCons{j, before})

# turned back, the reader's pairs are the ones before and then these
def push_back(
  ms: List<&2, Mem>,
  +pairs: Value.Json,
  +after: Value.Json
) -> {Value.reverse(push(ms, pairs), after) == Value.reverse(pairs,
  Value.reverse(push(ms, Value.JNil{}), after)) : Value.Json}:
  match ms:
    case Nil{}:
      {==}
    case Con{Mem{+key, +val}, +more}:
      +one = {Value.JPair{key, val, pairs} : Value.Json}
      +two = {Value.JPair{key, val, Value.JNil{}} : Value.Json}
      %Equal.sym(Value.Json, Value.reverse(push(more, one), after),
          Value.reverse(one, Value.reverse(push(more, Value.JNil{}), after)), push_back(more, one, after)) :
        {_ == Value.reverse(pairs, Value.reverse(push(more, two), after)) : Value.Json}
      %Equal.sym(Value.Json, Value.reverse(push(more, two), after),
          Value.reverse(two, Value.reverse(push(more, Value.JNil{}), after)), push_back(more, two, after)) :
        {Value.reverse(one, Value.reverse(push(more, Value.JNil{}), after)) == Value.reverse(pairs, _) : Value.Json}
      {==}

# so from none they are these
def push_chain(
  ms: List<&2, Mem>
) -> {Value.reverse(push(ms, Value.JNil{}), Value.JNil{}) == chain(ms) : Value.Json}:
  match ms:
    case Nil{}:
      {==}
    case Con{Mem{+key, +val}, +more}:
      +one = {Value.JPair{key, val, Value.JNil{}} : Value.Json}
      %Equal.sym(Value.Json, Value.reverse(push(more, one), Value.JNil{}),
          Value.reverse(one, Value.reverse(push(more, Value.JNil{}), Value.JNil{})),
          push_back(more, one, Value.JNil{})) :
        {_ == Value.JPair{key, val, chain(more)} : Value.Json}
      %Equal.sym(Value.Json, Value.reverse(push(more, Value.JNil{}), Value.JNil{}), chain(more), push_chain(more)) :
        {Value.JPair{key, val, _} == Value.JPair{key, val, chain(more)} : Value.Json}
      {==}

# the same of cells
def stack_back(
  js: List<&2, Value.Json>,
  +before: Value.Json,
  +after: Value.Json
) -> {Value.reverse(stack(js, before), after) == Value.reverse(before,
  Value.reverse(stack(js, Value.JNil{}), after)) : Value.Json}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      +one = {Value.JCons{j, before} : Value.Json}
      +two = {Value.JCons{j, Value.JNil{}} : Value.Json}
      %Equal.sym(Value.Json, Value.reverse(stack(more, one), after),
          Value.reverse(one, Value.reverse(stack(more, Value.JNil{}), after)), stack_back(more, one, after)) :
        {_ == Value.reverse(before, Value.reverse(stack(more, two), after)) : Value.Json}
      %Equal.sym(Value.Json, Value.reverse(stack(more, two), after),
          Value.reverse(two, Value.reverse(stack(more, Value.JNil{}), after)), stack_back(more, two, after)) :
        {Value.reverse(one, Value.reverse(stack(more, Value.JNil{}), after)) == Value.reverse(before, _)
          : Value.Json}
      {==}

# so from none they are these
def stack_cells(
  js: List<&2, Value.Json>
) -> {Value.reverse(stack(js, Value.JNil{}), Value.JNil{}) == cells(js) : Value.Json}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      +one = {Value.JCons{j, Value.JNil{}} : Value.Json}
      %Equal.sym(Value.Json, Value.reverse(stack(more, one), Value.JNil{}),
          Value.reverse(one, Value.reverse(stack(more, Value.JNil{}), Value.JNil{})),
          stack_back(more, one, Value.JNil{})) :
        {_ == Value.JCons{j, cells(more)} : Value.Json}
      %Equal.sym(Value.Json, Value.reverse(stack(more, Value.JNil{}), Value.JNil{}), cells(more), stack_cells(more)) :
        {Value.JCons{j, _} == Value.JCons{j, cells(more)} : Value.Json}
      {==}

# the items of such cells, onto those already read
def items_go(
  js: List<&2, Value.Json>,
  +acc: List<&2, Value.Json>
) -> {Value.items.go(cells(js), acc) == List.reverse.go(&2, Value.Json, js, acc) : List<&2, Value.Json>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      items_go(more, j <> acc)

# --- no member too many ---

# a name that none of some names is, differs from each of them
law differ:
  for +same: Bool
  for +name: String
  for +key: String
  for +names: List<&2, String>
  for +as_same: {String.eq(name, key) == same : Bool}
  for +free: {Declared.has(name, names) == False{} : Bool}
  for +among: {Declared.has(key, names) == True{} : Bool}
  {same == False{} : Bool}

# were they one, the name would be among them
def differ(same, name, key, names, as_same, free, among):
  match same:
    case False{}:
      {==}
    case True{}:
      +one = Text.text_equal(name, key, as_same)
      Empty.absurd({True{} == False{} : Bool}, Bools.absurd(
        Equal.trans(Bool, True{}, Declared.has(key, names), False{},
          Equal.sym(Bool, Declared.has(key, names), True{}, among),
          %one : {Declared.has(_, names) == False{} : Bool}
          free)))

# a name that is not among some names is not among those left of them
law free_without:
  for +name: String
  for +key: String
  for +names: List<&2, String>
  for +free: {Declared.has(name, names) == False{} : Bool}
  {Declared.has(name, Walked.without(key, names)) == False{} : Bool}

# by whether the first name is the one taken
law free_without.on:
  for +same: Bool
  for +name: String
  for +first: String
  for +more: List<&2, String>
  for +left: List<&2, String>
  for +one: {String.eq(name, first) == False{} : Bool}
  for +two: {Declared.has(name, more) == False{} : Bool}
  for +three: {Declared.has(name, left) == False{} : Bool}
  {Declared.has(name, Bool.pick(List<&2, String>, same, more, first <> left)) == False{} : Bool}

# by the cases of same
def free_without.on(same, name, first, more, left, one, two, three):
  match same:
    case True{}:
      two
    case False{}:
      %Equal.sym(Bool, String.eq(name, first), False{}, one) :
        {Bool.or(_, Declared.has(name, left)) == False{} : Bool}
      three

# by induction on names
def free_without(name, key, names, free):
  match names:
    case Nil{}:
      {==}
    case Con{+first, +more}:
      +one = Bools.neither_left(String.eq(name, first), Declared.has(name, more), free)
      +two = Bools.neither_right(String.eq(name, first), Declared.has(name, more), free)
      free_without.on(String.eq(first, key), name, first, more, Walked.without(key, more), one, two,
        free_without(name, key, more, two))

# members that are only of some names are of those and one they don't have
law only_mono:
  for +members: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +free: {Declared.has(name, names) == False{} : Bool}
  for +hh: {Walked.only(members, names) == True{} : Bool}
  {Walked.only(members, name <> names) == True{} : Bool}

# by induction on members, with differ and free_without
def only_mono(members, name, names, free, hh):
  match members:
    case Value.JPair{+key, +val, +more}:
      +among = Bools.left(Declared.has(key, names), Walked.only(more, Walked.without(key, names)), hh)
      +after = Bools.right(Declared.has(key, names), Walked.only(more, Walked.without(key, names)), hh)
      +apart = differ(String.eq(name, key), name, key, names, {==}, free, among)
      Bools.both(Declared.has(key, name <> names), Walked.only(more, Walked.without(key, name <> names)),
        Bools.or_right(String.eq(key, name), Declared.has(key, names), among),
        %Equal.sym(Bool, String.eq(name, key), False{}, apart) :
          {Walked.only(more, Bool.pick(List<&2, String>, _, names, name <> Walked.without(key, names)))
            == True{} : Bool}
        only_mono(more, name, Walked.without(key, names), free_without(name, key, names, free), after))
    case Value.JNil{}:
      {==}
    case Value.JNull{}:
      Empty.absurd({Walked.only(Value.JNull{}, name <> names) == True{} : Bool}, Bools.impossible(hh))
    case Value.JBool{+x}:
      Empty.absurd({Walked.only(Value.JBool{x}, name <> names) == True{} : Bool}, Bools.impossible(hh))
    case Value.JNum{+x}:
      Empty.absurd({Walked.only(Value.JNum{x}, name <> names) == True{} : Bool}, Bools.impossible(hh))
    case Value.JStr{+x}:
      Empty.absurd({Walked.only(Value.JStr{x}, name <> names) == True{} : Bool}, Bools.impossible(hh))
    case Value.JArr{+x}:
      Empty.absurd({Walked.only(Value.JArr{x}, name <> names) == True{} : Bool}, Bools.impossible(hh))
    case Value.JObj{+x}:
      Empty.absurd({Walked.only(Value.JObj{x}, name <> names) == True{} : Bool}, Bools.impossible(hh))
    case Value.JCons{+x, +y}:
      Empty.absurd({Walked.only(Value.JCons{x, y}, name <> names) == True{} : Bool}, Bools.impossible(hh))
    case Value.JSpan{+x, +y}:
      Empty.absurd({Walked.only(Value.JSpan{x, y}, name <> names) == True{} : Bool}, Bools.impossible(hh))
    case Value.JBind{+x, +y, +z, +w}:
      Empty.absurd({Walked.only(Value.JBind{x, y, z, w}, name <> names) == True{} : Bool}, Bools.impossible(hh))

# --- what a name is not among ---

# a name among some names is not one that isn't
def not_one(
  +key: String,
  +name: String,
  +names: List<&2, String>,
  free: {Declared.has(key, names) == False{} : Bool},
  among: {Declared.has(name, names) == True{} : Bool}
) -> {Value.find.eq(key, name) == False{} : Bool}:
  Equal.trans(Bool, Value.find.eq(key, name), String.eq(key, name), False{}, Text.find_as_text(key, name),
    differ(String.eq(key, name), key, name, names, {==}, free, among))

# --- which names members may have ---

# each member has one of the field names, or, where members are skipped, none
# of the record's
def keys(ms: List<&2, Mem>, +names: List<&2, String>, +record: List<&2, String>, +skips: Bool) ->  # noqa: L001,S003
  Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{Mem{+key, _}, more}:
      Bool.and(Bool.or(Declared.has(key, names), Bool.and(skips, Bool.not(Declared.has(key, record)))),
        keys(more, names, record, skips))

# no member has this name
def free(ms: List<&2, Mem>, +name: String) -> Bool:  # noqa: L001 only proofs read it
  match ms:
    case Nil{}:
      True{}
    case Con{Mem{key, _}, more}:
      Bool.and(Bool.not(Value.find.eq(key, name)), free(more, name))

# one of two that is not is not
def not_false(aa: Bool, e: {aa == False{} : Bool}) -> {Bool.not(aa) == True{} : Bool}:
  %Equal.sym(Bool, aa, False{}, e) : {Bool.not(_) == True{} : Bool}
  {==}

# a name that is among some names, and one that is not, differ
def not_one.rev(
  +key: String,
  +name: String,
  +names: List<&2, String>,
  among: {Declared.has(key, names) == True{} : Bool},
  free: {Declared.has(name, names) == False{} : Bool}
) -> {Value.find.eq(key, name) == False{} : Bool}:
  Equal.trans(Bool, Value.find.eq(key, name), String.eq(key, name), False{}, Text.find_as_text(key, name),
    Text.differ_back(name, key, differ(String.eq(name, key), name, key, names, {==}, free, among)))

# one member: its name is another than one of the record's that no later field
# has
def free_one(
  has: Bool,
  +key: String,
  +name: String,
  +names: List<&2, String>,
  +record: List<&2, String>,
  +skips: Bool,
  e: {Declared.has(key, names) == has : Bool},
  +ok: {Bool.or(has, Bool.and(skips, Bool.not(Declared.has(key, record)))) == True{} : Bool},
  +later: {Declared.has(name, names) == False{} : Bool},
  +among: {Declared.has(name, record) == True{} : Bool}
) -> {Value.find.eq(key, name) == False{} : Bool}:
  match has:
    case True{}:
      not_one.rev(key, name, names, e, later)
    case False{}:
      +unknown = Bools.not_true(Declared.has(key, record), Bools.right(skips, Bool.not(Declared.has(key, record)), ok))
      not_one(key, name, record, unknown, among)

# so members that may be there for the later fields leave this field's name free
def free_of(
  ms: List<&2, Mem>,
  +name: String,
  +names: List<&2, String>,
  +record: List<&2, String>,
  +skips: Bool,
  +ok: {keys(ms, names, record, skips) == True{} : Bool},
  +later: {Declared.has(name, names) == False{} : Bool},
  +among: {Declared.has(name, record) == True{} : Bool}
) -> {free(ms, name) == True{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Mem{+key, val}, +more}:
      +one = {Bool.or(Declared.has(key, names), Bool.and(skips, Bool.not(Declared.has(key, record)))) : Bool}
      +all = {keys(more, names, record, skips) : Bool}
      Bools.both(Bool.not(Value.find.eq(key, name)), free(more, name),
        not_false(Value.find.eq(key, name), free_one(Declared.has(key, names), key, name, names, record, skips, {==},
          Bools.left(one, all, ok), later, among)),
        free_of(more, name, names, record, skips, Bools.right(one, all, ok), later, among))

# one of two that held holds with one more before them
def wider(
  same: Bool,
  has: Bool,
  other: Bool,
  ok: {Bool.or(has, other) == True{} : Bool}
) -> {Bool.or(Bool.or(same, has), other) == True{} : Bool}:
  match same:
    case True{}:
      {==}
    case False{}:
      ok

# members that may be there for some fields may be for one more
def keys_more(
  ms: List<&2, Mem>,
  +name: String,
  +names: List<&2, String>,
  +record: List<&2, String>,
  +skips: Bool,
  +ok: {keys(ms, names, record, skips) == True{} : Bool}
) -> {keys(ms, name <> names, record, skips) == True{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Mem{+key, val}, +more}:
      +other = {Bool.and(skips, Bool.not(Declared.has(key, record))) : Bool}
      +one = {Bool.or(Declared.has(key, names), other) : Bool}
      +all = {keys(more, names, record, skips) : Bool}
      Bools.both(Bool.or(Declared.has(key, name <> names), other), keys(more, name <> names, record, skips),
        wider(String.eq(key, name), Declared.has(key, names), other, Bools.left(one, all, ok)),
        keys_more(more, name, names, record, skips, Bools.right(one, all, ok)))

# --- the members of a chain, taken by name ---

# the members without the first of a name
def drop.on(same: Bool, m: Mem, more: List<&2, Mem>, kept: List<&2, Mem>) -> List<&2, Mem>:
  match same:
    case True{}:
      more
    case False{}:
      m <> kept

# the members without any that has the name
def drop(ms: List<&2, Mem>, +name: String) -> List<&2, Mem>:  # noqa: L001 only proofs read it
  match ms:
    case Nil{}:
      Nil{}
    case Con{Mem{+key, +val}, +more}:
      drop.on(Value.find.eq(key, name), Mem{key, val}, more, drop(more, name))

# by whether the first member has the name
def without_one(
  same: Bool,
  +key: String,
  +val: Value.Json,
  +more: List<&2, Mem>,
  +name: String,
  ih: {Turns.without(chain(more), name) == chain(drop(more, name)) : Value.Json}
) -> {Turns.without.on(same, key, val, chain(more), Turns.without(chain(more), name))
  == chain(drop.on(same, Mem{key, val}, more, drop(more, name))) : Value.Json}:
  match same:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Value.Json, Turns.without(chain(more), name), chain(drop(more, name)), ih) :
        {Value.JPair{key, val, _} == Value.JPair{key, val, chain(drop(more, name))} : Value.Json}
      {==}

# what `turn` leaves of such an object is one
def without_chain(
  ms: List<&2, Mem>,
  +name: String
) -> {Turns.without(chain(ms), name) == chain(drop(ms, name)) : Value.Json}:
  match ms:
    case Nil{}:
      {==}
    case Con{Mem{+key, +val}, +more}:
      without_one(Value.find.eq(key, name), key, val, more, name, without_chain(more, name))

# the first member's part of being free, and the others'
def first_free(
  +key: String,
  +val: Value.Json,
  +more: List<&2, Mem>,
  +name: String,
  +ok: {free(Mem{key, val} <> more, name) == True{} : Bool}
) -> {Value.find.eq(key, name) == False{} : Bool}:
  Bools.not_true(Value.find.eq(key, name), Bools.left(Bool.not(Value.find.eq(key, name)), free(more, name), ok))

# a member of a free name is not found
def member_free(
  ms: List<&2, Mem>,
  +name: String,
  +ok: {free(ms, name) == True{} : Bool}
) -> {Check.member.in(chain(ms), name) == None{} : Maybe<&2, Value.Json>}:
  match ms:
    case Nil{}:
      {==}
    case Con{Mem{+key, +val}, +more}:
      %Equal.sym(Bool, Value.find.eq(key, name), False{}, first_free(key, val, more, name, ok)) :
        {Check.member.on(_, val, _u => Check.member.in(chain(more), name)) == None{} : Maybe<&2, Value.Json>}
      member_free(more, name, Bools.right(Bool.not(Value.find.eq(key, name)), free(more, name), ok))

# nor is anything taken out for it
def drop_free(
  ms: List<&2, Mem>,
  +name: String,
  +ok: {free(ms, name) == True{} : Bool}
) -> {drop(ms, name) == ms : List<&2, Mem>}:
  match ms:
    case Nil{}:
      {==}
    case Con{Mem{+key, +val}, +more}:
      +rest = Bools.right(Bool.not(Value.find.eq(key, name)), free(more, name), ok)
      %Equal.sym(Bool, Value.find.eq(key, name), False{}, first_free(key, val, more, name, ok)) :
        {drop.on(_, Mem{key, val}, more, drop(more, name)) == Mem{key, val} <> more : List<&2, Mem>}
      %Equal.sym(List<&2, Mem>, drop(more, name), more, drop_free(more, name, rest)) :
        {Mem{key, val} <> _ == Mem{key, val} <> more : List<&2, Mem>}
      {==}

# `turn` for a name no member has leaves the object as it is
def turn_free(
  +ms: List<&2, Mem>,
  +name: String,
  +ok: {free(ms, name) == True{} : Bool}
) -> {Quick.turn(Value.JObj{chain(ms)}, name) == (None{}, Value.JObj{chain(ms)}) : Quick.Found()}:
  %Equal.sym(Quick.Found(), Quick.turn(Value.JObj{chain(ms)}, name),
      (Check.member.in(chain(ms), name), Value.JObj{Turns.without(chain(ms), name)}),
      Turns.turn_is(Value.JObj{chain(ms)}, name)) :
    {_ == (None{}, Value.JObj{chain(ms)}) : Quick.Found()}
  %Equal.sym(Maybe<&2, Value.Json>, Check.member.in(chain(ms), name), None{}, member_free(ms, name, ok)) :
    {(_, Value.JObj{Turns.without(chain(ms), name)}) == (None{}, Value.JObj{chain(ms)}) : Quick.Found()}
  %Equal.sym(Value.Json, Turns.without(chain(ms), name), chain(drop(ms, name)), without_chain(ms, name)) :
    {(None{}, Value.JObj{_}) == (None{}, Value.JObj{chain(ms)}) : Quick.Found()}
  %Equal.sym(List<&2, Mem>, drop(ms, name), ms, drop_free(ms, name, ok)) :
    {(None{}, Value.JObj{chain(_)}) == (None{}, Value.JObj{chain(ms)}) : Quick.Found()}
  {==}

# --- a value read by a shape ---

# the reading in turn takes a value of this JSON value, whatever comes after
def Reads(+shape: S.Shape, +json: Value.Json, +value: S.Of(shape)) -> Type:  # noqa: L001 only proofs read it
  @+vs: List<&2, Value.Json> -> {Quick.read.turns(shape, json <> vs, shape)
    == Quick.cons(S.Of(shape), Some{value}, Quick.read.turns(shape, vs, shape))
    : Maybe<&2, List<&2, S.Of(shape)>>}

# nothing is read of no values
def turns_nil(
  shape: S.Shape,
  +record: S.Shape
) -> {Quick.read.turns(shape, [], record) == Some{[]} : Maybe<&2, List<&2, S.Of(shape)>>}:
  match shape:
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
    case S.End{}:
      {==}
    case S.Row{_, _, _, _, _}:
      {==}

# a list of these is read in turn as it is read at once

# a name changes nothing of that
def named_null(
  +name: String,
  +y: S.Shape,
  +u: S.Of(y),
  reads: {Quick.read.turns(y, [Value.JNull{}], y) == Some{[u]} : Maybe<&2, List<&2, S.Of(y)>>}
) -> {Quick.read.turns(S.Named{name, y}, [Value.JNull{}], S.Named{name, y}) == Some{[u]} : Maybe<&2, List<&2,
  S.Of(y)>>}:
  %Equal.sym(Maybe<&2, List<&2, S.Of(y)>>, Quick.read.turns(y, [Value.JNull{}], y), Some{[u]}, reads) :
    {Quick.cons(S.Of(y), Quick.first(S.Of(y), _), Quick.read.turns(S.Named{name, y}, [], S.Named{name, y}))
      == Some{[u]} : Maybe<&2, List<&2, S.Of(y)>>}
  %Equal.sym(Maybe<&2, List<&2, S.Of(y)>>, Quick.read.turns(S.Named{name, y}, [], S.Named{name, y}), Some{[]},
      turns_nil(S.Named{name, y}, S.Named{name, y})) :
    {Quick.cons(S.Of(y), Some{u}, _) == Some{[u]} : Maybe<&2, List<&2, S.Of(y)>>}
  {==}

# what is so of a shape is so of it by a name
def named_reads(
  +name: String,
  +y: S.Shape,
  found: &u: S.Of(y) -> {S.unsent(y) == Some{u} : Maybe<&2, S.Of(y)>} &  # noqa: S003 a premise over one line
    {Quick.read.turns(y, [Value.JNull{}], y) == Some{[u]} : Maybe<&2, List<&2, S.Of(y)>>}
) -> &u: S.Of(y) -> {S.unsent(S.Named{name, y}) == Some{u} : Maybe<&2, S.Of(y)>} &
  {Quick.read.turns(S.Named{name, y}, [Value.JNull{}], S.Named{name, y}) == Some{[u]}
    : Maybe<&2, List<&2, S.Of(y)>>}:
  (+u, p) = found
  (unsent, reads) = p
  (u, (unsent, named_null(name, y, u, reads)))

# a null read as a nullable is its none
def opt_null(
  +y: S.Shape
) -> {Quick.read.turns(S.Opt{y}, [Value.JNull{}], S.Opt{y}) == Some{[None{}]} : Maybe<&2, List<&2, Maybe<&2,
  S.Of(y)>>>}:
  %Equal.sym(Maybe<&2, List<&2, S.Of(y)>>, Quick.read.turns(y, [], y), Some{[]}, turns_nil(y, y)) :
    {Quick.cons(Maybe<&2, S.Of(y)>, Quick.perhaps(S.Of(y), _), Quick.read.turns(S.Opt{y}, [], S.Opt{y}))
      == Some{[None{}]} : Maybe<&2, List<&2, Maybe<&2, S.Of(y)>>>}
  %Equal.sym(Maybe<&2, List<&2, Maybe<&2, S.Of(y)>>>, Quick.read.turns(S.Opt{y}, [], S.Opt{y}), Some{[]},
      turns_nil(S.Opt{y}, S.Opt{y})) :
    {Quick.cons(Maybe<&2, S.Of(y)>, Some{None{}}, _) == Some{[None{}]}
      : Maybe<&2, List<&2, Maybe<&2, S.Of(y)>>>}
  {==}

# nothing is given of a member that isn't there
def nil_given(
  nullable: Bool
) -> {Quick.given(Bool.pick(S.Presence, nullable, S.Needed{}, S.Optional{}), None{}) == [] : List<&2, Value.Json>}:
  match nullable:
    case True{}:
      {==}
    case False{}:
      {==}

# --- a null in a field that may be missing ---

# a shape that may be null has a none, which reading a null by it gives
def null_reads(
  of: S.Shape,
  okay: {S.nullable(of) == True{} : Bool}
) -> &u: S.Of(of) -> {S.unsent(of) == Some{u} : Maybe<&2, S.Of(of)>} &
  {Quick.read.turns(of, [Value.JNull{}], of) == Some{[u]} : Maybe<&2, List<&2, S.Of(of)>>}:
  match of:
    case S.Opt{+y}:
      (None{}, ({==}, opt_null(y)))
    case S.Named{+name, +y}:
      named_reads(name, y, null_reads(y, okay))
    case S.Strict{y}:
      Empty.absurd(&u: S.Of(S.Strict{y}) -> {S.unsent(S.Strict{y}) == Some{u} : Maybe<&2, S.Of(S.Strict{y})>} &
        {Quick.read.turns(S.Strict{y}, [Value.JNull{}], S.Strict{y}) == Some{[u]}
          : Maybe<&2, List<&2, S.Of(S.Strict{y})>>},
        Bools.impossible(okay))
    case S.Dict{y}:
      Empty.absurd(&u: S.Of(S.Dict{y}) -> {S.unsent(S.Dict{y}) == Some{u} : Maybe<&2, S.Of(S.Dict{y})>} &
        {Quick.read.turns(S.Dict{y}, [Value.JNull{}], S.Dict{y}) == Some{[u]}
          : Maybe<&2, List<&2, S.Of(S.Dict{y})>>},
        Bools.impossible(okay))
    case S.Str{}:
      Empty.absurd(&u: S.Of(S.Str{}) -> {S.unsent(S.Str{}) == Some{u} : Maybe<&2, S.Of(S.Str{})>} &
        {Quick.read.turns(S.Str{}, [Value.JNull{}], S.Str{}) == Some{[u]} : Maybe<&2, List<&2, S.Of(S.Str{})>>},
        Bools.impossible(okay))
    case S.One{a}:
      Empty.absurd(&u: S.Of(S.One{a}) -> {S.unsent(S.One{a}) == Some{u} : Maybe<&2, S.Of(S.One{a})>} &
        {Quick.read.turns(S.One{a}, [Value.JNull{}], S.One{a}) == Some{[u]} : Maybe<&2, List<&2, S.Of(S.One{a})>>},
        Bools.impossible(okay))
    case S.Formed{form}:
      Empty.absurd(&u: S.Of(S.Formed{form}) -> {S.unsent(S.Formed{form}) == Some{u} : Maybe<&2, S.Of(S.Formed{form})>} &
        {Quick.read.turns(S.Formed{form}, [Value.JNull{}], S.Formed{form}) == Some{[u]} : Maybe<&2, List<&2,
          S.Of(S.Formed{form})>>},
        Bools.impossible(okay))
    case S.Whole{a, b}:
      Empty.absurd(&u: S.Of(S.Whole{a, b}) -> {S.unsent(S.Whole{a, b}) == Some{u} : Maybe<&2, S.Of(S.Whole{a, b})>} &
        {Quick.read.turns(S.Whole{a, b}, [Value.JNull{}], S.Whole{a, b}) == Some{[u]} : Maybe<&2, List<&2,
          S.Of(S.Whole{a, b})>>},
        Bools.impossible(okay))
    case S.Signed{a, b}:
      Empty.absurd(&u: S.Of(S.Signed{a, b}) -> {S.unsent(S.Signed{a, b}) == Some{u} : Maybe<&2, S.Of(S.Signed{a, b})>} &
        {Quick.read.turns(S.Signed{a, b}, [Value.JNull{}], S.Signed{a, b}) == Some{[u]} : Maybe<&2, List<&2,
          S.Of(S.Signed{a, b})>>},
        Bools.impossible(okay))
    case S.Dec{}:
      Empty.absurd(&u: S.Of(S.Dec{}) -> {S.unsent(S.Dec{}) == Some{u} : Maybe<&2, S.Of(S.Dec{})>} &
        {Quick.read.turns(S.Dec{}, [Value.JNull{}], S.Dec{}) == Some{[u]} : Maybe<&2, List<&2, S.Of(S.Dec{})>>},
        Bools.impossible(okay))
    case S.Flag{}:
      Empty.absurd(&u: S.Of(S.Flag{}) -> {S.unsent(S.Flag{}) == Some{u} : Maybe<&2, S.Of(S.Flag{})>} &
        {Quick.read.turns(S.Flag{}, [Value.JNull{}], S.Flag{}) == Some{[u]} : Maybe<&2, List<&2, S.Of(S.Flag{})>>},
        Bools.impossible(okay))
    case S.Many{a}:
      Empty.absurd(&u: S.Of(S.Many{a}) -> {S.unsent(S.Many{a}) == Some{u} : Maybe<&2, S.Of(S.Many{a})>} &
        {Quick.read.turns(S.Many{a}, [Value.JNull{}], S.Many{a}) == Some{[u]} : Maybe<&2, List<&2, S.Of(S.Many{a})>>},
        Bools.impossible(okay))
    case S.Obj{}:
      Empty.absurd(&u: S.Of(S.Obj{}) -> {S.unsent(S.Obj{}) == Some{u} : Maybe<&2, S.Of(S.Obj{})>} &
        {Quick.read.turns(S.Obj{}, [Value.JNull{}], S.Obj{}) == Some{[u]} : Maybe<&2, List<&2, S.Of(S.Obj{})>>},
        Bools.impossible(okay))
    case S.Any{}:
      Empty.absurd(&u: S.Of(S.Any{}) -> {S.unsent(S.Any{}) == Some{u} : Maybe<&2, S.Of(S.Any{})>} &
        {Quick.read.turns(S.Any{}, [Value.JNull{}], S.Any{}) == Some{[u]} : Maybe<&2, List<&2, S.Of(S.Any{})>>},
        Bools.impossible(okay))
    case S.End{}:
      Empty.absurd(&u: S.Of(S.End{}) -> {S.unsent(S.End{}) == Some{u} : Maybe<&2, S.Of(S.End{})>} &
        {Quick.read.turns(S.End{}, [Value.JNull{}], S.End{}) == Some{[u]} : Maybe<&2, List<&2, S.Of(S.End{})>>},
        Bools.impossible(okay))
    case S.Row{a, b, c, d, e}:
      Empty.absurd(&u: S.Of(S.Row{a, b, c, d, e}) -> {S.unsent(S.Row{a, b, c, d, e}) == Some{u} : Maybe<&2,
        S.Of(S.Row{a, b, c, d, e})>} &
        {Quick.read.turns(S.Row{a, b, c, d, e}, [Value.JNull{}], S.Row{a, b, c, d, e}) == Some{[u]} : Maybe<&2, List<&2,
          S.Of(S.Row{a, b, c, d, e})>>},
        Bools.impossible(okay))

# a shape that may not be null has no none
def never_unsent(
  of: S.Shape,
  hh: {S.nullable(of) == False{} : Bool}
) -> {S.unsent(of) == None{} : Maybe<&2, S.Of(of)>}:
  match of:
    case S.Opt{y}:
      Empty.absurd({S.unsent(S.Opt{y}) == None{} : Maybe<&2, S.Of(S.Opt{y})>},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, hh)))
    case S.Named{_, +y}:
      never_unsent(y, hh)
    case S.Strict{_}:
      {==}
    case S.Dict{_}:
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
    case S.Obj{}:
      {==}
    case S.Any{}:
      {==}
    case S.End{}:
      {==}
    case S.Row{_, _, _, _, _}:
      {==}

# whether there is one
def there(-A: Data, got: Maybe<&2, A>) -> Bool:  # noqa: L001 only proofs read it
  match got:
    case None{}:
      False{}
    case Some{_}:
      True{}

# whether there is one in what there is, or nothing at all
def there_in(-A: Data, got: Maybe<&2, Maybe<&2, A>>) -> Bool:  # noqa: L001 only proofs read it
  match got:
    case None{}:
      True{}
    case Some{value}:
      there(A, value)

# one value read is never read as none
def read_one(
  -A: Data,
  got: Maybe<&2, A>,
  hh: {Quick.perhaps(A, Quick.cons(A, got, Some{[]})) == Some{None{}} : Maybe<&2, Maybe<&2, A>>}
) -> {True{} == False{} : Bool}:
  match got:
    case None{}:
      Equal.sym(Bool, False{}, True{},
        Equal.cong(Maybe<&2, Maybe<&2, A>>, Bool, x => there(Maybe<&2, A>, x), None{}, Some{None{}}, hh))
    case Some{+value}:
      Equal.cong(Maybe<&2, Maybe<&2, A>>, Bool, x => there_in(A, x), Some{Some{value}}, Some{None{}}, hh)

# a list of these is read in turn as it is read at once
def turns_str(
  vs: List<&2, Value.Json>,
  +record: S.Shape
) -> {Quick.read.turns(S.Str{}, vs, record) == Quick.read(S.Str{}, vs) : Maybe<&2, List<&2, S.Of(S.Str{})>>}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a list of these is read in turn as it is read at once
def turns_one(
  vs: List<&2, Value.Json>,
  +names: List<&2, String>,
  +record: S.Shape
) -> {Quick.read.turns(S.One{names}, vs, record) == Quick.read(S.One{names}, vs) : Maybe<&2, List<&2,
  S.Of(S.One{names})>>}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a list of these is read in turn as it is read at once
def turns_formed(
  vs: List<&2, Value.Json>,
  +form: Form.Form,
  +record: S.Shape
) -> {Quick.read.turns(S.Formed{form}, vs, record) == Quick.read(S.Formed{form}, vs) : Maybe<&2, List<&2,
  S.Of(S.Formed{form})>>}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a list of these is read in turn as it is read at once
def turns_whole(
  vs: List<&2, Value.Json>,
  +low: U32,
  +high: Maybe<&2, U32>,
  +record: S.Shape
) -> {Quick.read.turns(S.Whole{low, high}, vs, record) == Quick.read(S.Whole{low, high}, vs) : Maybe<&2, List<&2,
  S.Of(S.Whole{low, high})>>}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a list of these is read in turn as it is read at once
def turns_signed(
  vs: List<&2, Value.Json>,
  +low: Maybe<&2, N.Int>,
  +high: Maybe<&2, N.Int>,
  +record: S.Shape
) -> {Quick.read.turns(S.Signed{low, high}, vs, record) == Quick.read(S.Signed{low, high}, vs) : Maybe<&2, List<&2,
  S.Of(S.Signed{low, high})>>}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a list of these is read in turn as it is read at once
def turns_dec(
  vs: List<&2, Value.Json>,
  +record: S.Shape
) -> {Quick.read.turns(S.Dec{}, vs, record) == Quick.read(S.Dec{}, vs) : Maybe<&2, List<&2, S.Of(S.Dec{})>>}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a list of these is read in turn as it is read at once
def turns_flag(
  vs: List<&2, Value.Json>,
  +record: S.Shape
) -> {Quick.read.turns(S.Flag{}, vs, record) == Quick.read(S.Flag{}, vs) : Maybe<&2, List<&2, S.Of(S.Flag{})>>}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a text
def reads_str(+txt: String) -> Reads(S.Str{}, Value.JStr{txt}, txt):  # noqa: L001 only proofs read it
  +vs =>
    %Equal.sym(Maybe<&2, List<&2, S.Of(S.Str{})>>, Quick.read.turns(S.Str{}, vs, S.Str{}), Quick.read(S.Str{}, vs),
        turns_str(vs, S.Str{})) :
      {Quick.read.turns(S.Str{}, Value.JStr{txt} <> vs, S.Str{}) == Quick.cons(S.Of(S.Str{}), Some{txt}, _)
        : Maybe<&2, List<&2, S.Of(S.Str{})>>}
    {==}

# one of some names
def reads_one(  # noqa: L001 only proofs read it
  +names: List<&2, String>,
  +txt: String,
  +value: String,
  e: {Quick.one(names, Some{txt}) == Some{value} : Maybe<&2, String>}
) -> Reads(S.One{names}, Value.JStr{txt}, value):
  +vs =>
    %Equal.sym(Maybe<&2, List<&2, S.Of(S.One{names})>>, Quick.read.turns(S.One{names}, vs, S.One{names}),
      Quick.read(S.One{names}, vs),
        turns_one(vs, names, S.One{names})) :
      {Quick.read.turns(S.One{names}, Value.JStr{txt} <> vs, S.One{names})
        == Quick.cons(S.Of(S.One{names}), Some{value}, _)
        : Maybe<&2, List<&2, S.Of(S.One{names})>>}
    %e : {Quick.read.turns(S.One{names}, Value.JStr{txt} <> vs, S.One{names})
      == Quick.cons(S.Of(S.One{names}), _, Quick.read(S.One{names}, vs))
      : Maybe<&2, List<&2, S.Of(S.One{names})>>}
    {==}

# a text of a form
def reads_formed(  # noqa: L001 only proofs read it
  +form: Form.Form,
  +txt: String,
  +value: String,
  e: {Quick.formed(form, Some{txt}) == Some{value} : Maybe<&2, String>}
) -> Reads(S.Formed{form}, Value.JStr{txt}, value):
  +vs =>
    %Equal.sym(Maybe<&2, List<&2, S.Of(S.Formed{form})>>, Quick.read.turns(S.Formed{form}, vs, S.Formed{form}),
      Quick.read(S.Formed{form}, vs),
        turns_formed(vs, form, S.Formed{form})) :
      {Quick.read.turns(S.Formed{form}, Value.JStr{txt} <> vs, S.Formed{form})
        == Quick.cons(S.Of(S.Formed{form}), Some{value}, _)
        : Maybe<&2, List<&2, S.Of(S.Formed{form})>>}
    %e : {Quick.read.turns(S.Formed{form}, Value.JStr{txt} <> vs, S.Formed{form})
      == Quick.cons(S.Of(S.Formed{form}), _, Quick.read(S.Formed{form}, vs))
      : Maybe<&2, List<&2, S.Of(S.Formed{form})>>}
    {==}

# a whole number
def reads_whole(  # noqa: L001 only proofs read it
  +low: U32,
  +high: Maybe<&2, U32>,
  +txt: String,
  +value: U32,
  e: {Quick.whole(low, high, Some{txt}) == Some{value} : Maybe<&2, U32>}
) -> Reads(S.Whole{low, high}, Value.JNum{txt}, value):
  +vs =>
    %Equal.sym(Maybe<&2, List<&2, S.Of(S.Whole{low, high})>>,
      Quick.read.turns(S.Whole{low, high}, vs, S.Whole{low, high}), Quick.read(S.Whole{low, high}, vs),
        turns_whole(vs, low, high, S.Whole{low, high})) :
      {Quick.read.turns(S.Whole{low, high}, Value.JNum{txt} <> vs, S.Whole{low, high})
        == Quick.cons(S.Of(S.Whole{low, high}), Some{value}, _)
        : Maybe<&2, List<&2, S.Of(S.Whole{low, high})>>}
    %e : {Quick.read.turns(S.Whole{low, high}, Value.JNum{txt} <> vs, S.Whole{low, high})
      == Quick.cons(S.Of(S.Whole{low, high}), _, Quick.read(S.Whole{low, high}, vs))
      : Maybe<&2, List<&2, S.Of(S.Whole{low, high})>>}
    {==}

# a signed number
def reads_signed(  # noqa: L001 only proofs read it
  +low: Maybe<&2, N.Int>,
  +high: Maybe<&2, N.Int>,
  +txt: String,
  +value: N.Int,
  e: {Quick.signed(low, high, Some{txt}) == Some{value} : Maybe<&2, N.Int>}
) -> Reads(S.Signed{low, high}, Value.JNum{txt}, value):
  +vs =>
    %Equal.sym(Maybe<&2, List<&2, S.Of(S.Signed{low, high})>>,
      Quick.read.turns(S.Signed{low, high}, vs, S.Signed{low, high}), Quick.read(S.Signed{low, high}, vs),
        turns_signed(vs, low, high, S.Signed{low, high})) :
      {Quick.read.turns(S.Signed{low, high}, Value.JNum{txt} <> vs, S.Signed{low, high})
        == Quick.cons(S.Of(S.Signed{low, high}), Some{value}, _)
        : Maybe<&2, List<&2, S.Of(S.Signed{low, high})>>}
    %e : {Quick.read.turns(S.Signed{low, high}, Value.JNum{txt} <> vs, S.Signed{low, high})
      == Quick.cons(S.Of(S.Signed{low, high}), _, Quick.read(S.Signed{low, high}, vs))
      : Maybe<&2, List<&2, S.Of(S.Signed{low, high})>>}
    {==}

# a decimal
def reads_dec(  # noqa: L001 only proofs read it
  +txt: String,
  +value: S.Decimal,
  e: {Quick.decimal(Some{txt}) == Some{value} : Maybe<&2, S.Decimal>}
) -> Reads(S.Dec{}, Value.JNum{txt}, value):
  +vs =>
    %Equal.sym(Maybe<&2, List<&2, S.Of(S.Dec{})>>, Quick.read.turns(S.Dec{}, vs, S.Dec{}), Quick.read(S.Dec{}, vs),
        turns_dec(vs, S.Dec{})) :
      {Quick.read.turns(S.Dec{}, Value.JNum{txt} <> vs, S.Dec{}) == Quick.cons(S.Of(S.Dec{}), Some{value}, _)
        : Maybe<&2, List<&2, S.Of(S.Dec{})>>}
    %e : {Quick.read.turns(S.Dec{}, Value.JNum{txt} <> vs, S.Dec{})
      == Quick.cons(S.Of(S.Dec{}), _, Quick.read(S.Dec{}, vs))
      : Maybe<&2, List<&2, S.Of(S.Dec{})>>}
    {==}

# true or false
def reads_flag(+value: Bool) -> Reads(S.Flag{}, Value.JBool{value}, value):  # noqa: L001 only proofs read it
  +vs =>
    %Equal.sym(Maybe<&2, List<&2, S.Of(S.Flag{})>>, Quick.read.turns(S.Flag{}, vs, S.Flag{}), Quick.read(S.Flag{}, vs),
        turns_flag(vs, S.Flag{})) :
      {Quick.read.turns(S.Flag{}, Value.JBool{value} <> vs, S.Flag{}) == Quick.cons(S.Of(S.Flag{}), Some{value}, _)
        : Maybe<&2, List<&2, S.Of(S.Flag{})>>}
    {==}

# null, where no value may stand
def reads_null(+of: S.Shape) -> Reads(S.Opt{of}, Value.JNull{}, None{}):  # noqa: L001 only proofs read it
  +vs =>
    %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, [], of), Some{[]}, turns_nil(of, of)) :
      {Quick.cons(Maybe<&2, S.Of(of)>, Quick.perhaps(S.Of(of), _), Quick.read.turns(S.Opt{of}, vs, S.Opt{of}))
        == Quick.cons(Maybe<&2, S.Of(of)>, Some{None{}}, Quick.read.turns(S.Opt{of}, vs, S.Opt{of}))
        : Maybe<&2, List<&2, S.Of(S.Opt{of})>>}
    {==}

# one value read alone
def reads_alone(
  +shape: S.Shape,
  +json: Value.Json,
  +value: S.Of(shape),
  reads: Reads(shape, json, value)
) -> {Quick.read.turns(shape, [json], shape) == Some{[value]} : Maybe<&2, List<&2, S.Of(shape)>>}:
  Equal.trans(Maybe<&2, List<&2, S.Of(shape)>>, Quick.read.turns(shape, [json], shape),
    Quick.cons(S.Of(shape), Some{value}, Quick.read.turns(shape, [], shape)), Some{[value]}, reads([]),
    Equal.cong(Maybe<&2, List<&2, S.Of(shape)>>, Maybe<&2, List<&2, S.Of(shape)>>,
      more => Quick.cons(S.Of(shape), Some{value}, more), Quick.read.turns(shape, [], shape), Some{[]},
      turns_nil(shape, shape)))

# a value that may be null and isn't
def reads_some(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +json: Value.Json,
  +value: S.Of(of),
  no: {Check.is_null(json) == False{} : Bool},
  reads: Reads(of, json, value)
) -> Reads(S.Opt{of}, json, Some{value}):
  +vs =>
    %Equal.sym(Bool, Check.is_null(json), False{}, no) :
      {Quick.cons(Maybe<&2, S.Of(of)>, Quick.perhaps(S.Of(of),
          Quick.read.turns(of, Bool.pick(List<&2, Value.Json>, _, Nil{}, [json]), of)),
        Quick.read.turns(S.Opt{of}, vs, S.Opt{of}))
        == Quick.cons(Maybe<&2, S.Of(of)>, Some{Some{value}}, Quick.read.turns(S.Opt{of}, vs, S.Opt{of}))
        : Maybe<&2, List<&2, S.Of(S.Opt{of})>>}
    %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, [json], of), Some{[value]},
        reads_alone(of, json, value, reads)) :
      {Quick.cons(Maybe<&2, S.Of(of)>, Quick.perhaps(S.Of(of), _), Quick.read.turns(S.Opt{of}, vs, S.Opt{of}))
        == Quick.cons(Maybe<&2, S.Of(of)>, Some{Some{value}}, Quick.read.turns(S.Opt{of}, vs, S.Opt{of}))
        : Maybe<&2, List<&2, S.Of(S.Opt{of})>>}
    {==}

# a named value is read as what it names
def reads_named(  # noqa: L001 only proofs read it
  +name: String,
  +of: S.Shape,
  +json: Value.Json,
  +value: S.Of(of),
  reads: Reads(of, json, value)
) -> Reads(S.Named{name, of}, json, value):
  +vs =>
    %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, [json], of), Some{[value]},
        reads_alone(of, json, value, reads)) :
      {Quick.cons(S.Of(of), Quick.first(S.Of(of), _), Quick.read.turns(S.Named{name, of}, vs, S.Named{name, of}))
        == Quick.cons(S.Of(of), Some{value}, Quick.read.turns(S.Named{name, of}, vs, S.Named{name, of}))
        : Maybe<&2, List<&2, S.Of(S.Named{name, of})>>}
    {==}

# one item before the others
def items_read(
  +of: S.Shape,
  +json: Value.Json,
  +value: S.Of(of),
  +js: List<&2, Value.Json>,
  +values: List<&2, S.Of(of)>,
  reads: Reads(of, json, value),
  others: {Quick.read.turns(of, js, of) == Some{values} : Maybe<&2, List<&2, S.Of(of)>>}
) -> {Quick.read.turns(of, json <> js, of) == Some{value <> values} : Maybe<&2, List<&2, S.Of(of)>>}:
  Equal.trans(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, json <> js, of),
    Quick.cons(S.Of(of), Some{value}, Quick.read.turns(of, js, of)), Some{value <> values}, reads(js),
    Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, List<&2, S.Of(of)>>,
      more => Quick.cons(S.Of(of), Some{value}, more), Quick.read.turns(of, js, of), Some{values}, others))

# turned twice, a list is as it was
def turned_twice(
  js: List<&2, Value.Json>,
  +acc: List<&2, Value.Json>,
  +tail: List<&2, Value.Json>
) -> {List.reverse.go(&2, Value.Json, List.reverse.go(&2, Value.Json, js, acc), tail)
  == List.reverse.go(&2, Value.Json, acc, List.append(&2, Value.Json, js, tail)) : List<&2, Value.Json>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      turned_twice(more, j <> acc, tail)

# nothing more after a list
def append_nil(
  js: List<&2, Value.Json>
) -> {List.append(&2, Value.Json, js, []) == js : List<&2, Value.Json>}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, xs => j <> xs, List.append(&2, Value.Json, more, []), more,
        append_nil(more))

# the items of an array of these
def items_cells(
  +js: List<&2, Value.Json>
) -> {Json.items(Value.JArr{cells(js)}) == js : List<&2, Value.Json>}:
  %Equal.sym(List<&2, Value.Json>, Value.items.go(cells(js), []), List.reverse.go(&2, Value.Json, js, []),
      items_go(js, [])) :
    {List.reverse(&2, Value.Json, _) == js : List<&2, Value.Json>}
  Equal.trans(List<&2, Value.Json>,
    List.reverse.go(&2, Value.Json, List.reverse.go(&2, Value.Json, js, []), []),
    List.append(&2, Value.Json, js, []), js, turned_twice(js, [], []), append_nil(js))

# an array of values each read
def reads_many(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +js: List<&2, Value.Json>,
  +values: List<&2, S.Of(of)>,
  all: {Quick.read.turns(of, js, of) == Some{values} : Maybe<&2, List<&2, S.Of(of)>>}
) -> Reads(S.Many{of}, Value.JArr{cells(js)}, values):
  +vs =>
    %Equal.sym(List<&2, Value.Json>, Json.items(Value.JArr{cells(js)}), js, items_cells(js)) :
      {Quick.cons(List<&2, S.Of(of)>, Quick.read.turns(of, _, of), Quick.read.turns(S.Many{of}, vs, S.Many{of}))
        == Quick.cons(List<&2, S.Of(of)>, Some{values}, Quick.read.turns(S.Many{of}, vs, S.Many{of}))
        : Maybe<&2, List<&2, S.Of(S.Many{of})>>}
    %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, js, of), Some{values}, all) :
      {Quick.cons(List<&2, S.Of(of)>, _, Quick.read.turns(S.Many{of}, vs, S.Many{of}))
        == Quick.cons(List<&2, S.Of(of)>, Some{values}, Quick.read.turns(S.Many{of}, vs, S.Many{of}))
        : Maybe<&2, List<&2, S.Of(S.Many{of})>>}
    {==}

# --- records ---

# every name is among these
def within(names: List<&2, String>, +record: List<&2, String>) -> Bool:  # noqa: L001 only proofs read it
  match names:
    case Nil{}:
      True{}
    case Con{name, more}:
      Bool.and(Declared.has(name, record), within(more, record))

# among more names still
def within_more(
  names: List<&2, String>,
  +first: String,
  +record: List<&2, String>,
  +ok: {within(names, record) == True{} : Bool}
) -> {within(names, first <> record) == True{} : Bool}:
  match names:
    case Nil{}:
      {==}
    case Con{+name, +more}:
      +one = {Declared.has(name, record) : Bool}
      +all = {within(more, record) : Bool}
      Bools.both(Declared.has(name, first <> record), within(more, first <> record),
        Bools.or_right(String.eq(name, first), one, Bools.left(one, all, ok)),
        within_more(more, first, record, Bools.right(one, all, ok)))

# names are among themselves
def within_self(names: List<&2, String>) -> {within(names, names) == True{} : Bool}:
  match names:
    case Nil{}:
      {==}
    case Con{+name, +more}:
      Bools.both(Declared.has(name, name <> more), within(more, name <> more),
        Bools.or_left(String.eq(name, name), Declared.has(name, more), Text.text_same(name)),
        within_more(more, name, more, within_self(more)))

# no member has a name of the record's
def untouched(
  ms: List<&2, Mem>,
  +record: List<&2, String>,
  +skips: Bool,
  +ok: {keys(ms, [], record, skips) == True{} : Bool}
) -> {Quick.untouched(chain(ms), record) == True{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Mem{+key, val}, +more}:
      +one = {Bool.and(skips, Bool.not(Declared.has(key, record))) : Bool}
      +all = {keys(more, [], record, skips) : Bool}
      Bools.both(Bool.not(Declared.has(key, record)), Quick.untouched(chain(more), record),
        Bools.right(skips, Bool.not(Declared.has(key, record)), Bools.left(one, all, ok)),
        untouched(more, record, skips, Bools.right(one, all, ok)))

# what is spent of such an object is whether it is untouched
def spent_chain(
  ms: List<&2, Mem>,
  +record: S.Shape
) -> {Quick.spent(Value.JObj{chain(ms)}, record) == Quick.untouched(chain(ms), Declared.names(record)) : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Mem{_, _}, _}:
      {==}

# a record's end
def reads_end(
  +ms: List<&2, Mem>,
  +record: S.Shape,
  +skips: Bool,
  ok: {keys(ms, [], Declared.names(record), skips) == True{} : Bool},
  +vs: List<&2, Value.Json>
) -> {Quick.read.turns(S.End{}, Value.JObj{chain(ms)} <> vs, record)
  == Quick.cons(Unit, Some{Unit{}}, Quick.read.turns(S.End{}, vs, record)) : Maybe<&2, List<&2, Unit>>}:
  %Equal.sym(Bool, Quick.spent(Value.JObj{chain(ms)}, record), True{},
      Equal.trans(Bool, Quick.spent(Value.JObj{chain(ms)}, record),
        Quick.untouched(chain(ms), Declared.names(record)), True{}, spent_chain(ms, record),
        untouched(ms, Declared.names(record), skips, ok))) :
    {Quick.cons(Unit, Quick.when(Unit, _, Some{Unit{}}), Quick.read.turns(S.End{}, vs, record))
      == Quick.cons(Unit, Some{Unit{}}, Quick.read.turns(S.End{}, vs, record)) : Maybe<&2, List<&2, Unit>>}
  {==}

# a field: what was taken out for it and what is left, and what each gives
def reads_row(
  +name: String,
  +says: String,
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  +got: Maybe<&2, Value.Json>,
  +members: Value.Json,
  +left: Value.Json,
  +held: S.Held(presence, S.Of(of)),
  +after: S.Of(rest),
  turned: {Quick.turn(Value.JObj{members}, name) == (got, left) : Quick.Found()},
  holds: {Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), got), of))  # noqa: S003
    == Some{held} : Maybe<&2,    S.Held(presence, S.Of(of))>},
  others: {Quick.read.turns(rest, [left], record) == Some{[after]} : Maybe<&2, List<&2, S.Of(rest)>>},
  +vs: List<&2, Value.Json>
) -> {Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JObj{members} <> vs, record)
  == Quick.cons(S.Of(S.Row{name, says, presence, of, rest}), Some{(held, after)},
  Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record)) : Maybe<&2, List<&2,
  S.Of(S.Row{name, says, presence, of, rest})>>}:
  %Equal.sym(Quick.Found(), Quick.turn(Value.JObj{members}, name), (got, left), turned) :
    {Quick.cons(S.Of(S.Row{name, says, presence, of, rest}),
      Quick.apart(Maybe<&2, S.Of(S.Row{name, says, presence, of, rest})>, _,
        g => l => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
          Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), g), of)),
          Quick.first(S.Of(rest), Quick.read.turns(rest, [l], record)))),
      Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record))
      == Quick.cons(S.Of(S.Row{name, says, presence, of, rest}), Some{(held, after)},
        Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record))
      : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
  %Equal.sym(Maybe<&2, S.Held(presence, S.Of(of))>,
      Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), got), of)), Some{held},
        holds) :
    {Quick.cons(S.Of(S.Row{name, says, presence, of, rest}),
      Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), _,
        Quick.first(S.Of(rest), Quick.read.turns(rest, [left], record))),
      Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record))
      == Quick.cons(S.Of(S.Row{name, says, presence, of, rest}), Some{(held, after)},
        Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record))
      : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
  %Equal.sym(Maybe<&2, List<&2, S.Of(rest)>>, Quick.read.turns(rest, [left], record), Some{[after]}, others) :
    {Quick.cons(S.Of(S.Row{name, says, presence, of, rest}),
      Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), Some{held}, Quick.first(S.Of(rest), _)),
      Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record))
      == Quick.cons(S.Of(S.Row{name, says, presence, of, rest}), Some{(held, after)},
        Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record))
      : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
  {==}

# a name is itself
def find_same(+name: String) -> {Value.find.eq(name, name) == True{} : Bool}:
  Equal.trans(Bool, Value.find.eq(name, name), String.eq(name, name), True{}, Text.find_as_text(name, name),
    Text.text_same(name))

# the next member, when it has the name, is the one taken
def turn_next(
  +name: String,
  +val: Value.Json,
  +others: Value.Json
) -> {Quick.turn(Value.JObj{Value.JPair{name, val, others}}, name) == (Some{val}, Value.JObj{others}) : Quick.Found()}:
  %Equal.sym(Bool, Value.find.eq(name, name), True{}, find_same(name)) :
    {Quick.turn.on(_, name, val, others, name) == (Some{val}, Value.JObj{others}) : Quick.Found()}
  {==}

# --- members no field names ---

# one such member first, then others that may be named: `turn` passes it by
def turn_past(
  +key: String,
  +val: Value.Json,
  +ms: List<&2, Mem>,
  +name: String,
  no: {Value.find.eq(key, name) == False{} : Bool}
) -> {Quick.turn(Value.JObj{Value.JPair{key, val, chain(ms)}}, name)
  == (Check.member.in(chain(ms), name), Value.JObj{Value.JPair{key, val, chain(drop(ms, name))}}) : Quick.Found()}:
  %Equal.sym(Quick.Found(), Quick.turn(Value.JObj{Value.JPair{key, val, chain(ms)}}, name),
      (Check.member.in(Value.JPair{key, val, chain(ms)}, name),
        Value.JObj{Turns.without(Value.JPair{key, val, chain(ms)}, name)}),
      Turns.turn_is(Value.JObj{Value.JPair{key, val, chain(ms)}}, name)) :
    {_ == (Check.member.in(chain(ms), name), Value.JObj{Value.JPair{key, val, chain(drop(ms, name))}})
      : Quick.Found()}
  %Equal.sym(Bool, Value.find.eq(key, name), False{}, no) :
    {(Check.member.on(_, val, _u => Check.member.in(chain(ms), name)),
      Value.JObj{Turns.without.on(_, key, val, chain(ms), Turns.without(chain(ms), name))})
      == (Check.member.in(chain(ms), name), Value.JObj{Value.JPair{key, val, chain(drop(ms, name))}})
      : Quick.Found()}
  %Equal.sym(Value.Json, Turns.without(chain(ms), name), chain(drop(ms, name)), without_chain(ms, name)) :
    {(Check.member.in(chain(ms), name), Value.JObj{Value.JPair{key, val, _}})
      == (Check.member.in(chain(ms), name), Value.JObj{Value.JPair{key, val, chain(drop(ms, name))}}) : Quick.Found()}
  {==}

# and of the others alone
def turn_of(
  +ms: List<&2, Mem>,
  +name: String
) -> {Quick.turn(Value.JObj{chain(ms)}, name) == (Check.member.in(chain(ms), name),
  Value.JObj{chain(drop(ms, name))}) : Quick.Found()}:
  %Equal.sym(Quick.Found(), Quick.turn(Value.JObj{chain(ms)}, name),
      (Check.member.in(chain(ms), name), Value.JObj{Turns.without(chain(ms), name)}),
      Turns.turn_is(Value.JObj{chain(ms)}, name)) :
    {_ == (Check.member.in(chain(ms), name), Value.JObj{chain(drop(ms, name))}) : Quick.Found()}
  %Equal.sym(Value.Json, Turns.without(chain(ms), name), chain(drop(ms, name)), without_chain(ms, name)) :
    {(Check.member.in(chain(ms), name), Value.JObj{_})
      == (Check.member.in(chain(ms), name), Value.JObj{chain(drop(ms, name))}) : Quick.Found()}
  {==}

# what a row declared right says of its parts
def record_of(
  +name: String,
  +of: S.Shape,
  +rest: S.Shape,
  +proper: {Bool.and(Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name,  # noqa: S003
    Declared.names(rest)))),
    Bool.and(Declared.proper(of), Declared.proper(rest))) == True{} : Bool}
) -> {Declared.is_record(rest) == True{} : Bool}:
  Bools.left(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest))),
    Bools.left(Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest)))),
      Bool.and(Declared.proper(of), Declared.proper(rest)), proper))

# a proper record's first name is none of the later ones
def later_free(
  +name: String,
  +of: S.Shape,
  +rest: S.Shape,
  +proper: {Bool.and(Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name,  # noqa: S003
    Declared.names(rest)))),
    Bool.and(Declared.proper(of), Declared.proper(rest))) == True{} : Bool}
) -> {Declared.has(name, Declared.names(rest)) == False{} : Bool}:
  Bools.not_true(Declared.has(name, Declared.names(rest)),
    Bools.right(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest))),
      Bools.left(Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest)))),
        Bool.and(Declared.proper(of), Declared.proper(rest)), proper)))

# the first field of a proper record has a proper shape
def proper_of(
  +name: String,
  +of: S.Shape,
  +rest: S.Shape,
  +proper: {Bool.and(Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name,  # noqa: S003
    Declared.names(rest)))),
    Bool.and(Declared.proper(of), Declared.proper(rest))) == True{} : Bool}
) -> {Declared.proper(of) == True{} : Bool}:
  Bools.left(Declared.proper(of), Declared.proper(rest),
    Bools.right(Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest)))),
      Bool.and(Declared.proper(of), Declared.proper(rest)), proper))

# and so have the fields after it
def proper_rest(
  +name: String,
  +of: S.Shape,
  +rest: S.Shape,
  +proper: {Bool.and(Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name,  # noqa: S003
    Declared.names(rest)))),
    Bool.and(Declared.proper(of), Declared.proper(rest))) == True{} : Bool}
) -> {Declared.proper(rest) == True{} : Bool}:
  Bools.right(Declared.proper(of), Declared.proper(rest),
    Bools.right(Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest)))),
      Bool.and(Declared.proper(of), Declared.proper(rest)), proper))

# a member no field of the record names changes nothing of what is read
def passed_by(
  shape: S.Shape,
  +key: String,
  +val: Value.Json,
  +ms: List<&2, Mem>,
  +record: S.Shape,
  +vs: List<&2, Value.Json>,
  +record_is: {Declared.is_record(shape) == True{} : Bool},
  +proper: {Declared.proper(shape) == True{} : Bool},
  +named: {within(Declared.names(shape), Declared.names(record)) == True{} : Bool},
  +unknown: {Declared.has(key, Declared.names(record)) == False{} : Bool}
) -> {Quick.read.turns(shape, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
  == Quick.read.turns(shape, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2, S.Of(shape)>>}:
  match shape:
    case S.End{}:
      %Equal.sym(Bool, Quick.spent(Value.JObj{chain(ms)}, record),
          Quick.untouched(chain(ms), Declared.names(record)), spent_chain(ms, record)) :
        {Quick.cons(Unit, Quick.when(Unit, Quick.untouched(Value.JPair{key, val, chain(ms)}, Declared.names(record)),
            Some{Unit{}}), Quick.read.turns(S.End{}, vs, record))
          == Quick.cons(Unit, Quick.when(Unit, _, Some{Unit{}}), Quick.read.turns(S.End{}, vs, record))
          : Maybe<&2, List<&2, Unit>>}
      %Equal.sym(Bool, Declared.has(key, Declared.names(record)), False{}, unknown) :
        {Quick.cons(Unit, Quick.when(Unit, Bool.and(Bool.not(_), Quick.untouched(chain(ms), Declared.names(record))),
            Some{Unit{}}), Quick.read.turns(S.End{}, vs, record))
          == Quick.cons(Unit, Quick.when(Unit, Quick.untouched(chain(ms), Declared.names(record)), Some{Unit{}}),
            Quick.read.turns(S.End{}, vs, record)) : Maybe<&2, List<&2, Unit>>}
      {==}
    case S.Row{+name, +says, +presence, +of, +rest}:
      +all = {Declared.names(record) : List<&2, String>}
      +first = {Declared.has(name, all) : Bool}
      +later = {within(Declared.names(rest), all) : Bool}
      +among = Bools.left(first, later, named)
      +no = not_one(key, name, all, unknown, among)
      +found = {Check.member.in(chain(ms), name) : Maybe<&2, Value.Json>}
      +there = {chain(drop(ms, name)) : Value.Json}
      %Equal.sym(Quick.Found(), Quick.turn(Value.JObj{Value.JPair{key, val, chain(ms)}}, name),
          (found, Value.JObj{Value.JPair{key, val, there}}), turn_past(key, val, ms, name, no)) :
        {Quick.cons(S.Of(S.Row{name, says, presence, of, rest}),
          Quick.apart(Maybe<&2, S.Of(S.Row{name, says, presence, of, rest})>, _,
            g => l => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
              Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), g), of)),
              Quick.first(S.Of(rest), Quick.read.turns(rest, [l], record)))),
          Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record))
          == Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JObj{chain(ms)} <> vs, record)
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      %Equal.sym(Quick.Found(), Quick.turn(Value.JObj{chain(ms)}, name), (found, Value.JObj{there}),
          turn_of(ms, name)) :
        {Quick.cons(S.Of(S.Row{name, says, presence, of, rest}),
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), found), of)),
            Quick.first(S.Of(rest), Quick.read.turns(rest, [Value.JObj{Value.JPair{key, val, there}}], record))),
          Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record))
          == Quick.cons(S.Of(S.Row{name, says, presence, of, rest}),
            Quick.apart(Maybe<&2, S.Of(S.Row{name, says, presence, of, rest})>, _,
              g => l => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
                Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), g), of)),
                Quick.first(S.Of(rest), Quick.read.turns(rest, [l], record)))),
            Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record))
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(rest)>>,
          Quick.read.turns(rest, [Value.JObj{Value.JPair{key, val, there}}], record),
          Quick.read.turns(rest, [Value.JObj{there}], record),
          passed_by(rest, key, val, drop(ms, name), record, [],
            record_of(name, of, rest, proper), proper_rest(name, of, rest, proper),
            Bools.right(first, later, named), unknown)) :
        {Quick.cons(S.Of(S.Row{name, says, presence, of, rest}),
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), found), of)),
            Quick.first(S.Of(rest), _)),
          Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record))
          == Quick.cons(S.Of(S.Row{name, says, presence, of, rest}),
            Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
              Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), found), of)),
              Quick.first(S.Of(rest), Quick.read.turns(rest, [Value.JObj{there}], record))),
            Quick.read.turns(S.Row{name, says, presence, of, rest}, vs, record))
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      {==}
    case S.Str{}:
      Empty.absurd({Quick.read.turns(S.Str{}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Str{}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2, S.Of(S.Str{})>>},
        Bools.impossible(record_is))
    case S.One{+x}:
      Empty.absurd({Quick.read.turns(S.One{x}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.One{x}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2, S.Of(S.One{x})>>},
        Bools.impossible(record_is))
    case S.Formed{+form}:
      Empty.absurd({Quick.read.turns(S.Formed{form}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Formed{form}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2,
          S.Of(S.Formed{form})>>},
        Bools.impossible(record_is))
    case S.Whole{+x, +y}:
      Empty.absurd({Quick.read.turns(S.Whole{x, y}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Whole{x, y}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2,
          S.Of(S.Whole{x, y})>>},
        Bools.impossible(record_is))
    case S.Signed{+x, +y}:
      Empty.absurd({Quick.read.turns(S.Signed{x, y}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Signed{x, y}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2,
          S.Of(S.Signed{x, y})>>},
        Bools.impossible(record_is))
    case S.Dec{}:
      Empty.absurd({Quick.read.turns(S.Dec{}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Dec{}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2, S.Of(S.Dec{})>>},
        Bools.impossible(record_is))
    case S.Flag{}:
      Empty.absurd({Quick.read.turns(S.Flag{}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Flag{}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2, S.Of(S.Flag{})>>},
        Bools.impossible(record_is))
    case S.Many{+x}:
      Empty.absurd({Quick.read.turns(S.Many{x}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Many{x}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2, S.Of(S.Many{x})>>},
        Bools.impossible(record_is))
    case S.Opt{+x}:
      Empty.absurd({Quick.read.turns(S.Opt{x}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Opt{x}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2, S.Of(S.Opt{x})>>},
        Bools.impossible(record_is))
    case S.Named{+x, +y}:
      Empty.absurd({Quick.read.turns(S.Named{x, y}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Named{x, y}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2,
          S.Of(S.Named{x, y})>>},
        Bools.impossible(record_is))
    case S.Strict{+y}:
      Empty.absurd({Quick.read.turns(S.Strict{y}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Strict{y}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2,
          S.Of(S.Strict{y})>>},
        Bools.impossible(record_is))
    case S.Dict{+y}:
      Empty.absurd({Quick.read.turns(S.Dict{y}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Dict{y}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2,
          S.Of(S.Dict{y})>>},
        Bools.impossible(record_is))
    case S.Obj{}:
      Empty.absurd({Quick.read.turns(S.Obj{}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Obj{}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2, S.Of(S.Obj{})>>},
        Bools.impossible(record_is))
    case S.Any{}:
      Empty.absurd({Quick.read.turns(S.Any{}, Value.JObj{Value.JPair{key, val, chain(ms)}} <> vs, record)
        == Quick.read.turns(S.Any{}, Value.JObj{chain(ms)} <> vs, record) : Maybe<&2, List<&2, S.Of(S.Any{})>>},
        Bools.impossible(record_is))
