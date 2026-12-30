# What a walk takes of a parsed value, the reading in turn takes too, and such
# a value's objects have no member that its record doesn't name, and none
# twice.
import Base
import ezjson@1.13.0.0/main.bend as Json
import ezjson@1.13.0.0/src/value.bend as Value
import ../../src/check.bend as Check
import ../../src/declared.bend as Declared
import ../../src/quick.bend as Quick
import ../../src/shape.bend as S
import ../../src/facts/bools.bend as Bools
import ../../src/facts/text.bend as Text
import ../../src/facts/turns.bend as Turns
import ../../laws/defs/Walked.bend as Walked
import ./Fit.bend as Fit

# --- every member is named ---

# what a record's walk takes has only members with its fields' names
law keys_fit:
  for +shape: S.Shape
  for +members: Value.Json
  for +record: {Declared.is_record(shape) == True{} : Bool}
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +hh: {Turns.some(List<&2, S.Of(shape)>, Fit.fit(shape, [Value.JObj{members}])) == True{} : Bool}
  {Fit.keys(members, Declared.names(shape)) == True{} : Bool}

# the fields after this one, of what is left once the next member was, or
# wasn't, taken
law keys_row:
  for +same: Bool
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +as_same: {Value.find.eq(key, name) == same : Bool}
  for +below: {Fit.keys(Fit.inner(Fit.left.of(Fit.head.on(same, key, val, others))), names) == True{} : Bool}
  {Fit.keys(Value.JPair{key, val, others}, name <> names) == True{} : Bool}

# by the cases of same
def keys_row(same, key, val, others, name, names, as_same, below):
  match same:
    case True{}:
      +spelt = {Equal.trans(Bool, String.eq(key, name), Value.find.eq(key, name), True{},
        Equal.sym(Bool, Value.find.eq(key, name), String.eq(key, name), Text.find_as_text(key, name)), as_same)
        : {String.eq(key, name) == True{} : Bool}}
      Bools.both(Declared.has(key, name <> names), Fit.keys(others, name <> names),
        Bools.or_left(String.eq(key, name), Declared.has(key, names), spelt),
        Fit.keys_more(others, name, names, below))
    case False{}:
      Fit.keys_more(Value.JPair{key, val, others}, name, names, below)

# the fields after the first are walked from what is left
law rest_fits:
  for +presence: S.Presence
  for +of: S.Shape
  for +rest: S.Shape
  for +name: String
  for +says: String
  for +members: Value.Json
  for +more: List<&2, Value.Json>
  for +hh: {Turns.some(List<&2, S.Of(S.Row{name, says, presence, of, rest})>,
    Fit.fit(S.Row{name, says, presence, of, rest}, Value.JObj{members} <> more)) == True{} : Bool}
  {Turns.some(List<&2, S.Of(rest)>, Fit.fit(rest, [Fit.left.of(Fit.head(members, name))])) == True{} : Bool}

# by Turns' lemmas on what is put together
def rest_fits(presence, of, rest, name, says, members, more, hh):
  +got = {Fit.got.of(Fit.head(members, name)) : Maybe<&2, Value.Json>}
  +one = {Quick.held(presence, S.Of(of), Fit.pick(Maybe<&2, List<&2, S.Of(of)>>, got,
    Fit.fit(of, Quick.given(presence, got)), Quick.read.turns(of, Quick.given(presence, got), of)))
    : Maybe<&2, S.Held(presence, S.Of(of))>}
  +walked = {Fit.fit(rest, [Fit.left.of(Fit.head(members, name))]) : Maybe<&2, List<&2, S.Of(rest)>>}
  +two = {Quick.first(S.Of(rest), walked) : Maybe<&2, S.Of(rest)>}
  Turns.some_first(S.Of(rest), walked,
    Turns.some_both.two(S.Held(presence, S.Of(of)), S.Of(rest), one, two,
      Turns.some_one(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), one, two),
        Fit.fit(S.Row{name, says, presence, of, rest}, more), hh)))

# what is left of an object is an object of these members
law left_object:
  for +members: Value.Json
  for +name: String
  {Value.JObj{Fit.inner(Fit.left.of(Fit.head(members, name)))} == Fit.left.of(Fit.head(members, name))
    : Value.Json}

# by the cases of same
law left_object.on:
  for +same: Bool
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  {Value.JObj{Fit.inner(Fit.left.of(Fit.head.on(same, key, val, others)))}
    == Fit.left.of(Fit.head.on(same, key, val, others)) : Value.Json}

# both ways leave an object
def left_object.on(same, key, val, others):
  match same:
    case True{}:
      {==}
    case False{}:
      {==}

# by the cases of members
def left_object(members, name):
  match members:
    case Value.JPair{+key, +val, +others}:
      left_object.on(Value.find.eq(key, name), key, val, others)
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JObj{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# the same, said of an object
law rest_obj:
  for +presence: S.Presence
  for +of: S.Shape
  for +rest: S.Shape
  for +name: String
  for +says: String
  for +members: Value.Json
  for +more: List<&2, Value.Json>
  for +hh: {Turns.some(List<&2, S.Of(S.Row{name, says, presence, of, rest})>,
    Fit.fit(S.Row{name, says, presence, of, rest}, Value.JObj{members} <> more)) == True{} : Bool}
  {Turns.some(List<&2, S.Of(rest)>, Fit.fit(rest, [Value.JObj{Fit.inner(Fit.left.of(Fit.head(members, name)))}]))
    == True{} : Bool}

# by rest_fits and left_object
def rest_obj(presence, of, rest, name, says, members, more, hh):
  %Equal.sym(Value.Json, Value.JObj{Fit.inner(Fit.left.of(Fit.head(members, name)))},
      Fit.left.of(Fit.head(members, name)), left_object(members, name)) :
    {Turns.some(List<&2, S.Of(rest)>, Fit.fit(rest, [_])) == True{} : Bool}
  rest_fits(presence, of, rest, name, says, members, more, hh)

# by the next member
law keys_head:
  for +members: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +below: {Fit.keys(Fit.inner(Fit.left.of(Fit.head(members, name))), names) == True{} : Bool}
  {Fit.keys(members, name <> names) == True{} : Bool}

# by the cases of members, with keys_row
def keys_head(members, name, names, below):
  match members:
    case Value.JPair{+key, +val, +others}:
      keys_row(Value.find.eq(key, name), key, val, others, name, names, {==}, below)
    case Value.JNil{}:
      {==}
    case Value.JNull{}:
      Fit.keys_more(Value.JNull{}, name, names, below)
    case Value.JBool{+x}:
      Fit.keys_more(Value.JBool{x}, name, names, below)
    case Value.JNum{+x}:
      Fit.keys_more(Value.JNum{x}, name, names, below)
    case Value.JStr{+x}:
      Fit.keys_more(Value.JStr{x}, name, names, below)
    case Value.JArr{+x}:
      Fit.keys_more(Value.JArr{x}, name, names, below)
    case Value.JObj{+x}:
      Fit.keys_more(Value.JObj{x}, name, names, below)
    case Value.JCons{+x, +y}:
      Fit.keys_more(Value.JCons{x, y}, name, names, below)
    case Value.JSpan{+x, +y}:
      Fit.keys_more(Value.JSpan{x, y}, name, names, below)
    case Value.JBind{+x, +y, +z, +w}:
      Fit.keys_more(Value.JBind{x, y, z, w}, name, names, below)

# by induction on shape
def keys_fit(shape, members, record, proper, hh):
  match shape:
    case S.End{}:
      match members:
        case Value.JNil{}:
          {==}
        case Value.JNull{}:
          Empty.absurd({Fit.keys(Value.JNull{}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JBool{+x}:
          Empty.absurd({Fit.keys(Value.JBool{x}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JNum{+x}:
          Empty.absurd({Fit.keys(Value.JNum{x}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JStr{+x}:
          Empty.absurd({Fit.keys(Value.JStr{x}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JArr{+x}:
          Empty.absurd({Fit.keys(Value.JArr{x}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JObj{+x}:
          Empty.absurd({Fit.keys(Value.JObj{x}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JCons{+x, +y}:
          Empty.absurd({Fit.keys(Value.JCons{x, y}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JPair{+x, +y, +z}:
          Empty.absurd({Fit.keys(Value.JPair{x, y, z}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JSpan{+x, +y}:
          Empty.absurd({Fit.keys(Value.JSpan{x, y}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JBind{+x, +y, +z, +w}:
          Empty.absurd({Fit.keys(Value.JBind{x, y, z, w}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
    case S.Row{+name, +says, +presence, +of, +rest}:
      +own = {Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest)))) : Bool}
      +inner = {Bool.and(Declared.proper(of), Declared.proper(rest)) : Bool}
      +next = {Fit.inner(Fit.left.of(Fit.head(members, name))) : Value.Json}
      +walked = rest_obj(presence, of, rest, name, says, members, [], hh)
      +below = keys_fit(rest, next,
        Bools.left(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest))),
          Bools.left(own, inner, proper)),
        Bools.right(Declared.proper(of), Declared.proper(rest), Bools.right(own, inner, proper)), walked)
      keys_head(members, name, Declared.names(rest), below)
    case S.Str{}:
      Empty.absurd({Fit.keys(members, Declared.names(S.Str{})) == True{} : Bool}, Bools.impossible(record))
    case S.One{+names}:
      Empty.absurd({Fit.keys(members, Declared.names(S.One{names})) == True{} : Bool}, Bools.impossible(record))
    case S.Whole{+low, +high}:
      Empty.absurd({Fit.keys(members, Declared.names(S.Whole{low, high})) == True{} : Bool}, Bools.impossible(record))
    case S.Signed{+low, +high}:
      Empty.absurd({Fit.keys(members, Declared.names(S.Signed{low, high})) == True{} : Bool}, Bools.impossible(record))
    case S.Dec{}:
      Empty.absurd({Fit.keys(members, Declared.names(S.Dec{})) == True{} : Bool}, Bools.impossible(record))
    case S.Flag{}:
      Empty.absurd({Fit.keys(members, Declared.names(S.Flag{})) == True{} : Bool}, Bools.impossible(record))
    case S.Many{+of}:
      Empty.absurd({Fit.keys(members, Declared.names(S.Many{of})) == True{} : Bool}, Bools.impossible(record))
    case S.Opt{+of}:
      Empty.absurd({Fit.keys(members, Declared.names(S.Opt{of})) == True{} : Bool}, Bools.impossible(record))
    case S.Named{+label, +of}:
      Empty.absurd({Fit.keys(members, Declared.names(S.Named{label, of})) == True{} : Bool}, Bools.impossible(record))
    case S.Obj{}:
      Empty.absurd({Fit.keys(members, Declared.names(S.Obj{})) == True{} : Bool}, Bools.impossible(record))
    case S.Any{}:
      Empty.absurd({Fit.keys(members, Declared.names(S.Any{})) == True{} : Bool}, Bools.impossible(record))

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

# what is left after the next member, with its name, is of the names
law only_head.on:
  for +same: Bool
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +as_same: {Value.find.eq(key, name) == same : Bool}
  for +free: {Declared.has(name, names) == False{} : Bool}
  for +below: {Walked.only(Fit.inner(Fit.left.of(Fit.head.on(same, key, val, others))), names) == True{} : Bool}
  {Walked.only(Value.JPair{key, val, others}, name <> names) == True{} : Bool}

# by the cases of same
def only_head.on(same, key, val, others, name, names, as_same, free, below):
  match same:
    case True{}:
      +one = Fit.eq_name(key, name, as_same)
      %Equal.sym(String, key, name, one) :
        {Walked.only(Value.JPair{_, val, others}, name <> names) == True{} : Bool}
      %Equal.sym(Bool, String.eq(name, name), True{}, Text.text_same(name)) :
        {Bool.and(Bool.or(_, Declared.has(name, names)),
          Walked.only(others, Bool.pick(List<&2, String>, _, names, name <> Walked.without(name, names))))
          == True{} : Bool}
      below
    case False{}:
      only_mono(Value.JPair{key, val, others}, name, names, free, below)

# by the next member
law only_head:
  for +members: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +free: {Declared.has(name, names) == False{} : Bool}
  for +below: {Walked.only(Fit.inner(Fit.left.of(Fit.head(members, name))), names) == True{} : Bool}
  {Walked.only(members, name <> names) == True{} : Bool}

# by the cases of members
def only_head(members, name, names, free, below):
  match members:
    case Value.JPair{+key, +val, +others}:
      only_head.on(Value.find.eq(key, name), key, val, others, name, names, {==}, free, below)
    case Value.JNull{}:
      only_mono(Value.JNull{}, name, names, free, below)
    case Value.JBool{+x}:
      only_mono(Value.JBool{x}, name, names, free, below)
    case Value.JNum{+x}:
      only_mono(Value.JNum{x}, name, names, free, below)
    case Value.JStr{+x}:
      only_mono(Value.JStr{x}, name, names, free, below)
    case Value.JArr{+x}:
      only_mono(Value.JArr{x}, name, names, free, below)
    case Value.JObj{+x}:
      only_mono(Value.JObj{x}, name, names, free, below)
    case Value.JNil{}:
      only_mono(Value.JNil{}, name, names, free, below)
    case Value.JCons{+x, +y}:
      only_mono(Value.JCons{x, y}, name, names, free, below)
    case Value.JSpan{+x, +y}:
      only_mono(Value.JSpan{x, y}, name, names, free, below)
    case Value.JBind{+x, +y, +z, +w}:
      only_mono(Value.JBind{x, y, z, w}, name, names, free, below)

# what a record's walk takes has no member but its fields', and none twice
law only_fit:
  for +shape: S.Shape
  for +members: Value.Json
  for +record: {Declared.is_record(shape) == True{} : Bool}
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +hh: {Turns.some(List<&2, S.Of(shape)>, Fit.fit(shape, [Value.JObj{members}])) == True{} : Bool}
  {Walked.only(members, Declared.names(shape)) == True{} : Bool}

# by induction on shape
def only_fit(shape, members, record, proper, hh):
  match shape:
    case S.End{}:
      match members:
        case Value.JNil{}:
          {==}
        case Value.JNull{}:
          Empty.absurd({Walked.only(Value.JNull{}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JBool{+x}:
          Empty.absurd({Walked.only(Value.JBool{x}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JNum{+x}:
          Empty.absurd({Walked.only(Value.JNum{x}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JStr{+x}:
          Empty.absurd({Walked.only(Value.JStr{x}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JArr{+x}:
          Empty.absurd({Walked.only(Value.JArr{x}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JObj{+x}:
          Empty.absurd({Walked.only(Value.JObj{x}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JCons{+x, +y}:
          Empty.absurd({Walked.only(Value.JCons{x, y}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JPair{+x, +y, +z}:
          Empty.absurd({Walked.only(Value.JPair{x, y, z}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JSpan{+x, +y}:
          Empty.absurd({Walked.only(Value.JSpan{x, y}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
        case Value.JBind{+x, +y, +z, +w}:
          Empty.absurd({Walked.only(Value.JBind{x, y, z, w}, Declared.names(S.End{})) == True{} : Bool}, Bools.impossible(hh))
    case S.Row{+name, +says, +presence, +of, +rest}:
      +own = {Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest)))) : Bool}
      +inner = {Bool.and(Declared.proper(of), Declared.proper(rest)) : Bool}
      +next = {Fit.inner(Fit.left.of(Fit.head(members, name))) : Value.Json}
      +first = Bools.left(own, inner, proper)
      +free = Bools.not_true(Declared.has(name, Declared.names(rest)),
        Bools.right(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest))), first))
      +below = only_fit(rest, next,
        Bools.left(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest))), first),
        Bools.right(Declared.proper(of), Declared.proper(rest), Bools.right(own, inner, proper)),
        rest_obj(presence, of, rest, name, says, members, [], hh))
      only_head(members, name, Declared.names(rest), free, below)
    case S.Str{}:
      Empty.absurd({Walked.only(members, Declared.names(S.Str{})) == True{} : Bool}, Bools.impossible(record))
    case S.One{+names}:
      Empty.absurd({Walked.only(members, Declared.names(S.One{names})) == True{} : Bool}, Bools.impossible(record))
    case S.Whole{+low, +high}:
      Empty.absurd({Walked.only(members, Declared.names(S.Whole{low, high})) == True{} : Bool}, Bools.impossible(record))
    case S.Signed{+low, +high}:
      Empty.absurd({Walked.only(members, Declared.names(S.Signed{low, high})) == True{} : Bool}, Bools.impossible(record))
    case S.Dec{}:
      Empty.absurd({Walked.only(members, Declared.names(S.Dec{})) == True{} : Bool}, Bools.impossible(record))
    case S.Flag{}:
      Empty.absurd({Walked.only(members, Declared.names(S.Flag{})) == True{} : Bool}, Bools.impossible(record))
    case S.Many{+of}:
      Empty.absurd({Walked.only(members, Declared.names(S.Many{of})) == True{} : Bool}, Bools.impossible(record))
    case S.Opt{+of}:
      Empty.absurd({Walked.only(members, Declared.names(S.Opt{of})) == True{} : Bool}, Bools.impossible(record))
    case S.Named{+label, +of}:
      Empty.absurd({Walked.only(members, Declared.names(S.Named{label, of})) == True{} : Bool}, Bools.impossible(record))
    case S.Obj{}:
      Empty.absurd({Walked.only(members, Declared.names(S.Obj{})) == True{} : Bool}, Bools.impossible(record))
    case S.Any{}:
      Empty.absurd({Walked.only(members, Declared.names(S.Any{})) == True{} : Bool}, Bools.impossible(record))

# --- the reading in turn takes it too ---

# no member of these has a name that none of theirs is
law unseen:
  for +members: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +free: {Declared.has(name, names) == False{} : Bool}
  for +hh: {Fit.keys(members, names) == True{} : Bool}
  {Check.member.in(members, name) == None{} : Maybe<&2, Value.Json>}

# nor is any of them taken out for it
law kept:
  for +members: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +free: {Declared.has(name, names) == False{} : Bool}
  for +hh: {Fit.keys(members, names) == True{} : Bool}
  {Turns.without(members, name) == members : Value.Json}

# a member of one of the names is not the name's
law other:
  for +key: String
  for +name: String
  for +names: List<&2, String>
  for +free: {Declared.has(name, names) == False{} : Bool}
  for +among: {Declared.has(key, names) == True{} : Bool}
  {Value.find.eq(key, name) == False{} : Bool}

# by differ, and Text's lemmas
def other(key, name, names, free, among):
  Equal.trans(Bool, Value.find.eq(key, name), String.eq(key, name), False{}, Text.find_as_text(key, name),
    Text.differ_back(name, key, differ(String.eq(name, key), name, key, names, {==}, free, among)))

# by induction on members
def unseen(members, name, names, free, hh):
  match members:
    case Value.JPair{+key, +val, +more}:
      +among = Bools.left(Declared.has(key, names), Fit.keys(more, names), hh)
      +after = Bools.right(Declared.has(key, names), Fit.keys(more, names), hh)
      %Equal.sym(Bool, Value.find.eq(key, name), False{}, other(key, name, names, free, among)) :
        {Check.member.on(_, val, _u => Check.member.in(more, name)) == None{} : Maybe<&2, Value.Json>}
      unseen(more, name, names, free, after)
    case Value.JNil{}:
      {==}
    case Value.JNull{}:
      Empty.absurd({Check.member.in(Value.JNull{}, name) == None{} : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JBool{+x}:
      Empty.absurd({Check.member.in(Value.JBool{x}, name) == None{} : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JNum{+x}:
      Empty.absurd({Check.member.in(Value.JNum{x}, name) == None{} : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JStr{+x}:
      Empty.absurd({Check.member.in(Value.JStr{x}, name) == None{} : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JArr{+x}:
      Empty.absurd({Check.member.in(Value.JArr{x}, name) == None{} : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JObj{+x}:
      Empty.absurd({Check.member.in(Value.JObj{x}, name) == None{} : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JCons{+x, +y}:
      Empty.absurd({Check.member.in(Value.JCons{x, y}, name) == None{} : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JSpan{+x, +y}:
      Empty.absurd({Check.member.in(Value.JSpan{x, y}, name) == None{} : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JBind{+x, +y, +z, +w}:
      Empty.absurd({Check.member.in(Value.JBind{x, y, z, w}, name) == None{} : Maybe<&2, Value.Json>}, Bools.impossible(hh))

# by induction on members
def kept(members, name, names, free, hh):
  match members:
    case Value.JPair{+key, +val, +more}:
      +among = Bools.left(Declared.has(key, names), Fit.keys(more, names), hh)
      +after = Bools.right(Declared.has(key, names), Fit.keys(more, names), hh)
      %Equal.sym(Bool, Value.find.eq(key, name), False{}, other(key, name, names, free, among)) :
        {Turns.without.on(_, key, val, more, Turns.without(more, name)) == Value.JPair{key, val, more} : Value.Json}
      %Equal.sym(Value.Json, Turns.without(more, name), more, kept(more, name, names, free, after)) :
        {Value.JPair{key, val, _} == Value.JPair{key, val, more} : Value.Json}
      {==}
    case Value.JNil{}:
      {==}
    case Value.JNull{}:
      Empty.absurd({Turns.without(Value.JNull{}, name) == Value.JNull{} : Value.Json}, Bools.impossible(hh))
    case Value.JBool{+x}:
      Empty.absurd({Turns.without(Value.JBool{x}, name) == Value.JBool{x} : Value.Json}, Bools.impossible(hh))
    case Value.JNum{+x}:
      Empty.absurd({Turns.without(Value.JNum{x}, name) == Value.JNum{x} : Value.Json}, Bools.impossible(hh))
    case Value.JStr{+x}:
      Empty.absurd({Turns.without(Value.JStr{x}, name) == Value.JStr{x} : Value.Json}, Bools.impossible(hh))
    case Value.JArr{+x}:
      Empty.absurd({Turns.without(Value.JArr{x}, name) == Value.JArr{x} : Value.Json}, Bools.impossible(hh))
    case Value.JObj{+x}:
      Empty.absurd({Turns.without(Value.JObj{x}, name) == Value.JObj{x} : Value.Json}, Bools.impossible(hh))
    case Value.JCons{+x, +y}:
      Empty.absurd({Turns.without(Value.JCons{x, y}, name) == Value.JCons{x, y} : Value.Json}, Bools.impossible(hh))
    case Value.JSpan{+x, +y}:
      Empty.absurd({Turns.without(Value.JSpan{x, y}, name) == Value.JSpan{x, y} : Value.Json}, Bools.impossible(hh))
    case Value.JBind{+x, +y, +z, +w}:
      Empty.absurd({Turns.without(Value.JBind{x, y, z, w}, name) == Value.JBind{x, y, z, w} : Value.Json}, Bools.impossible(hh))

# a name that the members don't have leaves them as they are
law turn_miss:
  for +members: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +free: {Declared.has(name, names) == False{} : Bool}
  for +hh: {Fit.keys(members, names) == True{} : Bool}
  {Quick.turn(Value.JObj{members}, name) == (None{}, Value.JObj{members}) : Quick.Found()}

# by Turns.turn_is, with unseen and kept
def turn_miss(members, name, names, free, hh):
  %Equal.sym(Quick.Found(), Quick.turn(Value.JObj{members}, name),
      (Check.member(Value.JObj{members}, name), Turns.left(Value.JObj{members}, name)),
      Turns.turn_is(Value.JObj{members}, name)) :
    {_ == (None{}, Value.JObj{members}) : Quick.Found()}
  %Equal.sym(Maybe<&2, Value.Json>, Check.member.in(members, name), None{},
      unseen(members, name, names, free, hh)) :
    {(_, Value.JObj{Turns.without(members, name)}) == (None{}, Value.JObj{members}) : Quick.Found()}
  %Equal.sym(Value.Json, Turns.without(members, name), members, kept(members, name, names, free, hh)) :
    {(None{}, Value.JObj{_}) == (None{}, Value.JObj{members}) : Quick.Found()}
  {==}

# the reading in turn finds what the walk took
law turn_head.on:
  for +same: Bool
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +as_same: {Value.find.eq(key, name) == same : Bool}
  for +free: {Declared.has(name, names) == False{} : Bool}
  for +hh: {Fit.keys(Fit.inner(Fit.left.of(Fit.head.on(same, key, val, others))), names) == True{} : Bool}
  {Quick.turn.on(Value.find.eq(key, name), key, val, others, name)
    == (Fit.got.of(Fit.head.on(same, key, val, others)), Fit.left.of(Fit.head.on(same, key, val, others)))
    : Quick.Found()}

# by the cases of same
def turn_head.on(same, key, val, others, name, names, as_same, free, hh):
  match same:
    case True{}:
      %Equal.sym(Bool, Value.find.eq(key, name), True{}, as_same) :
        {Quick.turn.on(_, key, val, others, name) == (Some{val}, Value.JObj{others}) : Quick.Found()}
      {==}
    case False{}:
      turn_miss(Value.JPair{key, val, others}, name, names, free, hh)

# the same, of any members
law turn_head:
  for +members: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +free: {Declared.has(name, names) == False{} : Bool}
  for +hh: {Fit.keys(Fit.inner(Fit.left.of(Fit.head(members, name))), names) == True{} : Bool}
  {Quick.turn(Value.JObj{members}, name)
    == (Fit.got.of(Fit.head(members, name)), Fit.left.of(Fit.head(members, name))) : Quick.Found()}

# by the cases of members
def turn_head(members, name, names, free, hh):
  match members:
    case Value.JPair{+key, +val, +others}:
      turn_head.on(Value.find.eq(key, name), key, val, others, name, names, {==}, free, hh)
    case Value.JNull{}:
      turn_miss(Value.JNull{}, name, names, free, hh)
    case Value.JBool{+x}:
      turn_miss(Value.JBool{x}, name, names, free, hh)
    case Value.JNum{+x}:
      turn_miss(Value.JNum{x}, name, names, free, hh)
    case Value.JStr{+x}:
      turn_miss(Value.JStr{x}, name, names, free, hh)
    case Value.JArr{+x}:
      turn_miss(Value.JArr{x}, name, names, free, hh)
    case Value.JObj{+x}:
      turn_miss(Value.JObj{x}, name, names, free, hh)
    case Value.JNil{}:
      turn_miss(Value.JNil{}, name, names, free, hh)
    case Value.JCons{+x, +y}:
      turn_miss(Value.JCons{x, y}, name, names, free, hh)
    case Value.JSpan{+x, +y}:
      turn_miss(Value.JSpan{x, y}, name, names, free, hh)
    case Value.JBind{+x, +y, +z, +w}:
      turn_miss(Value.JBind{x, y, z, w}, name, names, free, hh)

# a field's reading in turn: as the walk's when the member was there
law part:
  for +presence: S.Presence
  for +of: S.Shape
  for +got: Maybe<&2, Value.Json>
  for +hh: {Turns.some(S.Held(presence, S.Of(of)), Quick.held(presence, S.Of(of),
    Fit.pick(Maybe<&2, List<&2, S.Of(of)>>, got, Fit.fit(of, Quick.given(presence, got)),
      Quick.read.turns(of, Quick.given(presence, got), of)))) == True{} : Bool}
  for ih: @+h: {Turns.some(List<&2, S.Of(of)>, Fit.fit(of, Quick.given(presence, got))) == True{} : Bool}
    -> {Quick.read.turns(of, Quick.given(presence, got), of) == Fit.fit(of, Quick.given(presence, got))
      : Maybe<&2, List<&2, S.Of(of)>>}
  {Quick.read.turns(of, Quick.given(presence, got), of)
    == Fit.pick(Maybe<&2, List<&2, S.Of(of)>>, got, Fit.fit(of, Quick.given(presence, got)),
      Quick.read.turns(of, Quick.given(presence, got), of))
    : Maybe<&2, List<&2, S.Of(of)>>}

# by the cases of got
def part(presence, of, got, hh, ih):
  match got:
    case Some{value}:
      ih(Turns.some_held(presence, S.Of(of), Fit.fit(of, Quick.given(presence, Some{value})), hh))
    case None{}:
      {==}

# the reading in turn takes what the walk takes, as it does
law turns_fit:
  for +shape: S.Shape
  for +values: List<&2, Value.Json>
  for +record: S.Shape
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +hh: {Turns.some(List<&2, S.Of(shape)>, Fit.fit(shape, values)) == True{} : Bool}
  {Quick.read.turns(shape, values, record) == Fit.fit(shape, values) : Maybe<&2, List<&2, S.Of(shape)>>}

# by induction on shape and values
def turns_fit(shape, values, record, proper, hh):
  match shape values:
    case S.Str{} Nil{}:
      {==}
    case S.One{_} Nil{}:
      {==}
    case S.Whole{_, _} Nil{}:
      {==}
    case S.Signed{_, _} Nil{}:
      {==}
    case S.Dec{} Nil{}:
      {==}
    case S.Flag{} Nil{}:
      {==}
    case S.Many{_} Nil{}:
      {==}
    case S.Opt{_} Nil{}:
      {==}
    case S.Named{_, _} Nil{}:
      {==}
    case S.Obj{} Nil{}:
      {==}
    case S.Any{} Nil{}:
      {==}
    case S.End{} Nil{}:
      {==}
    case S.Row{_, _, _, _, _} Nil{}:
      {==}
    case S.Str{} Con{_, _}:
      {==}
    case S.One{_} Con{_, _}:
      {==}
    case S.Whole{_, _} Con{_, _}:
      {==}
    case S.Signed{_, _} Con{_, _}:
      {==}
    case S.Dec{} Con{_, _}:
      {==}
    case S.Flag{} Con{_, _}:
      {==}
    case S.Obj{} Con{+value, +more}:
      Empty.absurd({Quick.read.turns(S.Obj{}, value <> more, record) == None{}
        : Maybe<&2, List<&2, S.Of(S.Obj{})>>}, Bools.impossible(hh))
    case S.Any{} Con{+value, +more}:
      Empty.absurd({Quick.read.turns(S.Any{}, value <> more, record) == None{}
        : Maybe<&2, List<&2, S.Of(S.Any{})>>}, Bools.impossible(hh))
    case S.Many{+of} Con{+value, +more}:
      match value:
        case Value.JArr{+cells}:
          +items = {Json.items(Value.JArr{cells}) : List<&2, Value.Json>}
          +one = {Fit.fit(of, items) : Maybe<&2, List<&2, S.Of(of)>>}
          +two = {Fit.fit(S.Many{of}, more) : Maybe<&2, List<&2, List<&2, S.Of(of)>>>}
          %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, items, of), one,
              turns_fit(of, items, of, proper, Turns.some_one(List<&2, S.Of(of)>, one, two, hh))) :
            {Quick.cons(List<&2, S.Of(of)>, _, Quick.read.turns(S.Many{of}, more, record))
              == Quick.cons(List<&2, S.Of(of)>, one, two) : Maybe<&2, List<&2, S.Of(S.Many{of})>>}
          %Equal.sym(Maybe<&2, List<&2, List<&2, S.Of(of)>>>, Quick.read.turns(S.Many{of}, more, record), two,
              turns_fit(S.Many{of}, more, record, proper,
                Turns.some_more(List<&2, S.Of(of)>, one, two, hh))) :
            {Quick.cons(List<&2, S.Of(of)>, one, _)
              == Quick.cons(List<&2, S.Of(of)>, one, two) : Maybe<&2, List<&2, S.Of(S.Many{of})>>}
          {==}
        case Value.JNull{}:
          Empty.absurd({Quick.read.turns(S.Many{of}, Value.JNull{} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JBool{+x}:
          Empty.absurd({Quick.read.turns(S.Many{of}, Value.JBool{x} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JNum{+x}:
          Empty.absurd({Quick.read.turns(S.Many{of}, Value.JNum{x} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JStr{+x}:
          Empty.absurd({Quick.read.turns(S.Many{of}, Value.JStr{x} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JObj{+x}:
          Empty.absurd({Quick.read.turns(S.Many{of}, Value.JObj{x} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JNil{}:
          Empty.absurd({Quick.read.turns(S.Many{of}, Value.JNil{} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JCons{+x, +y}:
          Empty.absurd({Quick.read.turns(S.Many{of}, Value.JCons{x, y} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JPair{+x, +y, +z}:
          Empty.absurd({Quick.read.turns(S.Many{of}, Value.JPair{x, y, z} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JSpan{+x, +y}:
          Empty.absurd({Quick.read.turns(S.Many{of}, Value.JSpan{x, y} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JBind{+x, +y, +z, +w}:
          Empty.absurd({Quick.read.turns(S.Many{of}, Value.JBind{x, y, z, w} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
    case S.Opt{+of} Con{+value, +more}:
      +inside = {Fit.fit(of, Quick.unless.null(value)) : Maybe<&2, List<&2, S.Of(of)>>}
      +one = {Quick.perhaps(S.Of(of), inside) : Maybe<&2, Maybe<&2, S.Of(of)>>}
      +two = {Fit.fit(S.Opt{of}, more) : Maybe<&2, List<&2, Maybe<&2, S.Of(of)>>>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, Quick.unless.null(value), of), inside,
          turns_fit(of, Quick.unless.null(value), of, proper,
            Turns.some_perhaps(S.Of(of), inside, Turns.some_one(Maybe<&2, S.Of(of)>, one, two, hh)))) :
        {Quick.cons(Maybe<&2, S.Of(of)>, Quick.perhaps(S.Of(of), _), Quick.read.turns(S.Opt{of}, more, record))
          == Quick.cons(Maybe<&2, S.Of(of)>, one, two) : Maybe<&2, List<&2, S.Of(S.Opt{of})>>}
      %Equal.sym(Maybe<&2, List<&2, Maybe<&2, S.Of(of)>>>, Quick.read.turns(S.Opt{of}, more, record), two,
          turns_fit(S.Opt{of}, more, record, proper, Turns.some_more(Maybe<&2, S.Of(of)>, one, two, hh))) :
        {Quick.cons(Maybe<&2, S.Of(of)>, one, _) == Quick.cons(Maybe<&2, S.Of(of)>, one, two) : Maybe<&2, List<&2, S.Of(S.Opt{of})>>}
      {==}
    case S.Named{+label, +of} Con{+value, +more}:
      +inside = {Fit.fit(of, [value]) : Maybe<&2, List<&2, S.Of(of)>>}
      +one = {Quick.first(S.Of(of), inside) : Maybe<&2, S.Of(of)>}
      +two = {Fit.fit(S.Named{label, of}, more) : Maybe<&2, List<&2, S.Of(of)>>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, [value], of), inside,
          turns_fit(of, [value], of, proper,
            Turns.some_first(S.Of(of), inside, Turns.some_one(S.Of(of), one, two, hh)))) :
        {Quick.cons(S.Of(of), Quick.first(S.Of(of), _), Quick.read.turns(S.Named{label, of}, more, record))
          == Quick.cons(S.Of(of), one, two) : Maybe<&2, List<&2, S.Of(S.Named{label, of})>>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(S.Named{label, of}, more, record), two,
          turns_fit(S.Named{label, of}, more, record, proper, Turns.some_more(S.Of(of), one, two, hh))) :
        {Quick.cons(S.Of(of), one, _) == Quick.cons(S.Of(of), one, two) : Maybe<&2, List<&2, S.Of(S.Named{label, of})>>}
      {==}
    case S.End{} Con{+value, +more}:
      match value:
        case Value.JObj{+members}:
          match members:
            case Value.JNil{}:
              +two = {Fit.fit(S.End{}, more) : Maybe<&2, List<&2, Unit>>}
              %Equal.sym(Maybe<&2, List<&2, Unit>>, Quick.read.turns(S.End{}, more, record), two,
                  turns_fit(S.End{}, more, record, proper,
                    Turns.some_more(Unit, Some{Unit{}}, two, hh))) :
                {Quick.cons(Unit, Some{Unit{}}, _) == Quick.cons(Unit, Some{Unit{}}, two)
                  : Maybe<&2, List<&2, Unit>>}
              {==}
            case Value.JNull{}:
              Empty.absurd({Quick.read.turns(S.End{}, Value.JObj{Value.JNull{}} <> more, record) == None{}
                : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
            case Value.JBool{+x}:
              Empty.absurd({Quick.read.turns(S.End{}, Value.JObj{Value.JBool{x}} <> more, record) == None{}
                : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
            case Value.JNum{+x}:
              Empty.absurd({Quick.read.turns(S.End{}, Value.JObj{Value.JNum{x}} <> more, record) == None{}
                : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
            case Value.JStr{+x}:
              Empty.absurd({Quick.read.turns(S.End{}, Value.JObj{Value.JStr{x}} <> more, record) == None{}
                : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
            case Value.JArr{+x}:
              Empty.absurd({Quick.read.turns(S.End{}, Value.JObj{Value.JArr{x}} <> more, record) == None{}
                : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
            case Value.JObj{+x}:
              Empty.absurd({Quick.read.turns(S.End{}, Value.JObj{Value.JObj{x}} <> more, record) == None{}
                : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
            case Value.JCons{+x, +y}:
              Empty.absurd({Quick.read.turns(S.End{}, Value.JObj{Value.JCons{x, y}} <> more, record) == None{}
                : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
            case Value.JPair{+x, +y, +z}:
              Empty.absurd({Quick.read.turns(S.End{}, Value.JObj{Value.JPair{x, y, z}} <> more, record) == None{}
                : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
            case Value.JSpan{+x, +y}:
              Empty.absurd({Quick.read.turns(S.End{}, Value.JObj{Value.JSpan{x, y}} <> more, record) == None{}
                : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
            case Value.JBind{+x, +y, +z, +w}:
              Empty.absurd({Quick.read.turns(S.End{}, Value.JObj{Value.JBind{x, y, z, w}} <> more, record) == None{}
                : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
        case Value.JNull{}:
          Empty.absurd({Quick.read.turns(S.End{}, Value.JNull{} <> more, record) == None{}
            : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
        case Value.JBool{+x}:
          Empty.absurd({Quick.read.turns(S.End{}, Value.JBool{x} <> more, record) == None{}
            : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
        case Value.JNum{+x}:
          Empty.absurd({Quick.read.turns(S.End{}, Value.JNum{x} <> more, record) == None{}
            : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
        case Value.JStr{+x}:
          Empty.absurd({Quick.read.turns(S.End{}, Value.JStr{x} <> more, record) == None{}
            : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
        case Value.JArr{+x}:
          Empty.absurd({Quick.read.turns(S.End{}, Value.JArr{x} <> more, record) == None{}
            : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
        case Value.JNil{}:
          Empty.absurd({Quick.read.turns(S.End{}, Value.JNil{} <> more, record) == None{}
            : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
        case Value.JCons{+x, +y}:
          Empty.absurd({Quick.read.turns(S.End{}, Value.JCons{x, y} <> more, record) == None{}
            : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
        case Value.JPair{+x, +y, +z}:
          Empty.absurd({Quick.read.turns(S.End{}, Value.JPair{x, y, z} <> more, record) == None{}
            : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
        case Value.JSpan{+x, +y}:
          Empty.absurd({Quick.read.turns(S.End{}, Value.JSpan{x, y} <> more, record) == None{}
            : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
        case Value.JBind{+x, +y, +z, +w}:
          Empty.absurd({Quick.read.turns(S.End{}, Value.JBind{x, y, z, w} <> more, record) == None{}
            : Maybe<&2, List<&2, Unit>>}, Bools.impossible(hh))
    case S.Row{+name, +says, +presence, +of, +rest} Con{+value, +more}:
      match value:
        case Value.JObj{+members}:
          +own = {Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest)))) : Bool}
          +inner = {Bool.and(Declared.proper(of), Declared.proper(rest)) : Bool}
          +first = Bools.left(own, inner, proper)
          +both = Bools.right(own, inner, proper)
          +record_rest = Bools.left(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest))),
            first)
          +free = Bools.not_true(Declared.has(name, Declared.names(rest)),
            Bools.right(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest))), first))
          +proper_of = Bools.left(Declared.proper(of), Declared.proper(rest), both)
          +proper_rest = Bools.right(Declared.proper(of), Declared.proper(rest), both)
          +got = {Fit.got.of(Fit.head(members, name)) : Maybe<&2, Value.Json>}
          +next = {Fit.left.of(Fit.head(members, name)) : Value.Json}
          +taken = {Fit.pick(Maybe<&2, List<&2, S.Of(of)>>, got, Fit.fit(of, Quick.given(presence, got)),
            Quick.read.turns(of, Quick.given(presence, got), of)) : Maybe<&2, List<&2, S.Of(of)>>}
          +one = {Quick.held(presence, S.Of(of), taken) : Maybe<&2, S.Held(presence, S.Of(of))>}
          +walked = {Fit.fit(rest, [next]) : Maybe<&2, List<&2, S.Of(rest)>>}
          +two = {Quick.first(S.Of(rest), walked) : Maybe<&2, S.Of(rest)>}
          +head = {Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), one, two) : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
          +tail = {Fit.fit(S.Row{name, says, presence, of, rest}, more) : Maybe<&2, List<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>>}
          +one_holds = Turns.some_both.one(S.Held(presence, S.Of(of)), S.Of(rest), one, two,
            Turns.some_one(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, head, tail, hh))
          +seen = turn_head(members, name, Declared.names(rest), free,
            keys_fit(rest, Fit.inner(next), record_rest, proper_rest,
              rest_obj(presence, of, rest, name, says, members, more, hh)))
          %Equal.sym(Quick.Found(), Quick.turn(Value.JObj{members}, name), (got, next), seen) :
            {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
              Quick.apart(Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>, _,
                got => left => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
                  Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(presence, got), of)),
                  Quick.first(S.Of(rest), Quick.read.turns(rest, [left], record)))),
              Quick.read.turns(S.Row{name, says, presence, of, rest}, more, record))
              == Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, head, tail) : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
          %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, Quick.given(presence, got), of), taken,
              part(presence, of, got, one_holds,
                h => turns_fit(of, Quick.given(presence, got), of, proper_of, h))) :
            {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
              Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), Quick.held(presence, S.Of(of), _),
                Quick.first(S.Of(rest), Quick.read.turns(rest, [next], record))),
              Quick.read.turns(S.Row{name, says, presence, of, rest}, more, record))
              == Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, head, tail) : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
          %Equal.sym(Maybe<&2, List<&2, S.Of(rest)>>, Quick.read.turns(rest, [next], record), walked,
              turns_fit(rest, [next], record, proper_rest, rest_fits(presence, of, rest, name, says, members, more, hh))) :
            {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
              Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), one, Quick.first(S.Of(rest), _)),
              Quick.read.turns(S.Row{name, says, presence, of, rest}, more, record))
              == Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, head, tail) : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
          %Equal.sym(Maybe<&2, List<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>>, Quick.read.turns(S.Row{name, says, presence, of, rest}, more, record), tail,
              turns_fit(S.Row{name, says, presence, of, rest}, more, record, proper,
                Turns.some_more(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, head, tail, hh))) :
            {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, head, _) == Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, head, tail)
              : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
          {==}
        case Value.JNull{}:
          Empty.absurd({Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JNull{} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}, Bools.impossible(hh))
        case Value.JBool{+x}:
          Empty.absurd({Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JBool{x} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}, Bools.impossible(hh))
        case Value.JNum{+x}:
          Empty.absurd({Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JNum{x} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}, Bools.impossible(hh))
        case Value.JStr{+x}:
          Empty.absurd({Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JStr{x} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}, Bools.impossible(hh))
        case Value.JArr{+x}:
          Empty.absurd({Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JArr{x} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}, Bools.impossible(hh))
        case Value.JNil{}:
          Empty.absurd({Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JNil{} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}, Bools.impossible(hh))
        case Value.JCons{+x, +y}:
          Empty.absurd({Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JCons{x, y} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}, Bools.impossible(hh))
        case Value.JPair{+x, +y, +z}:
          Empty.absurd({Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JPair{x, y, z} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}, Bools.impossible(hh))
        case Value.JSpan{+x, +y}:
          Empty.absurd({Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JSpan{x, y} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}, Bools.impossible(hh))
        case Value.JBind{+x, +y, +z, +w}:
          Empty.absurd({Quick.read.turns(S.Row{name, says, presence, of, rest}, Value.JBind{x, y, z, w} <> more, record) == None{}
            : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}, Bools.impossible(hh))

# --- one value ---

# nothing to hold of no value, and nothing holds of one
def Absent(-A: Data, got: Maybe<&2, A>) -> Type:
  match got:
    case None{}:
      Unit
    case Some{_}:
      Empty

# no value is some value
law none_some:
  for -A: Data
  for -value: A
  for hh: {None{} == Some{value} : Maybe<&2, A>}
  Empty

# by rewriting
def none_some(A, value, hh):
  %hh : Absent(A, _)
  Unit{}

# a value's text closes its objects, when the walk takes it
law closed_fit:
  for +shape: S.Shape
  for +json: Value.Json
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +hh: {Turns.some(List<&2, S.Of(shape)>, Fit.fit(shape, [json])) == True{} : Bool}
  {Walked.closed(shape, json) == True{} : Bool}

# by the cases of shape and json, with only_fit
def closed_fit(shape, json, proper, hh):
  match shape:
    case S.Row{+name, +says, +presence, +of, +rest}:
      match json:
        case Value.JObj{+members}:
          only_fit(S.Row{name, says, presence, of, rest}, members, {==}, proper, hh)
        case Value.JNull{}:
          {==}
        case Value.JBool{+x}:
          {==}
        case Value.JNum{+x}:
          {==}
        case Value.JStr{+x}:
          {==}
        case Value.JArr{+x}:
          {==}
        case Value.JNil{}:
          {==}
        case Value.JCons{+x, +y}:
          {==}
        case Value.JPair{+x, +y, +z}:
          {==}
        case Value.JSpan{+x, +y}:
          {==}
        case Value.JBind{+x, +y, +z, +w}:
          {==}
    case S.End{}:
      match json:
        case Value.JObj{+members}:
          only_fit(S.End{}, members, {==}, proper, hh)
        case Value.JNull{}:
          {==}
        case Value.JBool{+x}:
          {==}
        case Value.JNum{+x}:
          {==}
        case Value.JStr{+x}:
          {==}
        case Value.JArr{+x}:
          {==}
        case Value.JNil{}:
          {==}
        case Value.JCons{+x, +y}:
          {==}
        case Value.JPair{+x, +y, +z}:
          {==}
        case Value.JSpan{+x, +y}:
          {==}
        case Value.JBind{+x, +y, +z, +w}:
          {==}
    case S.Str{}:
      {==}
    case S.One{_}:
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
    case S.Obj{}:
      {==}
    case S.Any{}:
      {==}

# what the walk takes of the parsed text, the reading of that text gives
law reading_fit:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +parsed: Maybe<&2, Value.Json>
  for +value: S.Of(shape)
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +hh: {Fit.fitted(shape, parsed) == Some{value} : Maybe<&2, S.Of(shape)>}
  {Walked.reading(shape, way, parsed) == Some{value} : Maybe<&2, S.Of(shape)>}

# by closed_fit and turns_fit
def reading_fit(shape, way, parsed, value, proper, hh):
  match parsed:
    case None{}:
      Empty.absurd({None{} == Some{value} : Maybe<&2, S.Of(shape)>}, none_some(S.Of(shape), value, hh))
    case Some{+json}:
      +walked = {Fit.fit(shape, [json]) : Maybe<&2, List<&2, S.Of(shape)>>}
      +holds = Turns.some_first(S.Of(shape), walked,
        %Equal.sym(Maybe<&2, S.Of(shape)>, Quick.first(S.Of(shape), walked), Some{value}, hh) :
          {Turns.some(S.Of(shape), _) == True{} : Bool}
        {==})
      %Equal.sym(Bool, Walked.closed(shape, json), True{}, closed_fit(shape, json, proper, holds)) :
        {Walked.of(_, shape, way, json) == Some{value} : Maybe<&2, S.Of(shape)>}
      %Equal.sym(Bool, Declared.proper(shape), True{}, proper) :
        {Walked.good(S.Of(shape), Quick.else(S.Of(shape),
          Quick.first(S.Of(shape), Quick.read.by(_, shape, [json])),
          _u => Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}])))) == Some{value}
          : Maybe<&2, S.Of(shape)>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(shape)>>, Quick.read.turns(shape, [json], shape), walked,
          turns_fit(shape, [json], shape, proper, holds)) :
        {Walked.good(S.Of(shape), Quick.else(S.Of(shape), Quick.first(S.Of(shape), _),
          _u => Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}])))) == Some{value}
          : Maybe<&2, S.Of(shape)>}
      %Equal.sym(Maybe<&2, S.Of(shape)>, Quick.first(S.Of(shape), walked), Some{value}, hh) :
        {Walked.good(S.Of(shape), Quick.else(S.Of(shape), _,
          _u => Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}])))) == Some{value}
          : Maybe<&2, S.Of(shape)>}
      {==}
