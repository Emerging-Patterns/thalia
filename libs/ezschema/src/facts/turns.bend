# A record read member by member is read as it is read by looking each field up
# in the object.
import Base
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value
import ../check.bend as Check
import ../declared.bend as Declared
import ../quick.bend as Quick
import ../shape.bend as S
import ./bools.bend as Bools
import ./cells.bend as Cells
import ./text.bend as Text

# --- one field ---

# what the fields after one of this name are read from
def left(value: Value.Json, +name: String) -> Value.Json:  # noqa: L001 only proofs read it
  match value:
    case Value.JObj{Value.JPair{+key, val, +others}}:
      Bool.pick(Value.Json, Value.find.eq(key, name), Value.JObj{others},
        Value.JObj{Value.JPair{key, val, others}})
    case other:
      other

# the first member, once it is known whether it has the name
law turn_on:
  for same: Bool
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  for +hh: {Value.find.eq(key, name) == same : Bool}
  {Quick.turn.on(same, key, val, others, name)
    == (Check.member(Value.JObj{Value.JPair{key, val, others}}, name),
      Bool.pick(Value.Json, same, Value.JObj{others},
        Value.JObj{Value.JPair{key, val, others}}))
    : Quick.Found()}

# by the cases of same
def turn_on(same, key, val, others, name, hh):
  match same:
    case True{}:
      %Equal.sym(Bool, Value.find.eq(key, name), True{}, hh) :
        {(Some{val}, Value.JObj{others})
          == (Check.member.on(_, val, _u => Check.member.in(others, name)),
            Value.JObj{others}) : Quick.Found()}
      {==}
    case False{}:
      {==}

# a field is found as `Check.member` finds it
law turn_is:
  for value: Value.Json
  for +name: String
  {Quick.turn(value, name) == (Check.member(value, name), left(value, name))
    : Quick.Found()}

# by the cases of value
def turn_is(value, name):
  match value:
    case Value.JObj{members}:
      match members:
        case Value.JPair{+key, +val, +others}:
          turn_on(Value.find.eq(key, name), key, val, others, name, {==})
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
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# --- the fields after it ---

# a record is read the same from two values that have the same for its field's
# name and read the same for the fields after it
law row_same:
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +of: S.Shape
  for +rest: S.Shape
  for +one: Value.Json
  for +two: Value.Json
  for +here: {Check.member(one, name) == Check.member(two, name)
    : Maybe<&2, Value.Json>}
  for +after: {Quick.read(rest, [one]) == Quick.read(rest, [two])
    : Maybe<&2, List<&2, S.Of(rest)>>}
  {Quick.read(S.Row{name, says, presence, of, rest}, [one])
    == Quick.read(S.Row{name, says, presence, of, rest}, [two])
    : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}

# by rewriting both
def row_same(name, says, presence, of, rest, one, two, here, after):
  %here :
    {Quick.read(S.Row{name, says, presence, of, rest}, [one])
      == Quick.cons(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
          Quick.held(presence, S.Of(of),
            Quick.read(of, Quick.given(presence, _))),
          Quick.first(S.Of(rest), Quick.read(rest, [two]))),
        Some{Nil{}})
      : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
  %after :
    {Quick.read(S.Row{name, says, presence, of, rest}, [one])
      == Quick.cons(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
          Quick.held(presence, S.Of(of),
            Quick.read(of, Quick.given(presence, Check.member(one, name)))),
          Quick.first(S.Of(rest), _)),
        Some{Nil{}})
      : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
  {==}

# a record that has no field of a member's name is read the same without the
# member
law past:
  for +rest: S.Shape
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  for +same: {key == name : String}
  for +record: {Declared.is_record(rest) == True{} : Bool}
  for +proper: {Declared.proper(rest) == True{} : Bool}
  for +free: {Declared.has(name, Declared.names(rest)) == False{} : Bool}
  {Quick.read(rest, [Value.JObj{others}])
    == Quick.read(rest, [Value.JObj{Value.JPair{key, val, others}}])
    : Maybe<&2, List<&2, S.Of(rest)>>}

# by induction on rest, with row_same and Cells.member_past
def past(rest, key, val, others, name, same, record, proper, free):
  match rest:
    case S.End{}:
      {==}
    case S.Row{+next, +says, +presence, +of, +after}:
      +one = {Value.JObj{others} : Value.Json}
      +two = {Value.JObj{Value.JPair{key, val, others}} : Value.Json}
      +shape = {Bool.and(Declared.is_record(after),
        Bool.not(Declared.has(next, Declared.names(after)))) : Bool}
      +inner = {Bool.and(Declared.proper(of), Declared.proper(after)) : Bool}
      +first = Bools.left(shape, inner, proper)
      +second = Bools.right(shape, inner, proper)
      +apart = Bools.neither_left(String.eq(name, next),
        Declared.has(name, Declared.names(after)), free)
      +differ = {Equal.trans(Bool, String.eq(key, next), String.eq(name, next),
        False{}, Equal.cong(String, Bool, xx => String.eq(xx, next), key, name,
          same), apart) : {String.eq(key, next) == False{} : Bool}}
      row_same(next, says, presence, of, after, one, two,
        Equal.sym(Maybe<&2, Value.Json>, Check.member(two, next),
          Check.member(one, next),
          Cells.member_past(key, val, others, next, differ)),
        past(after, key, val, others, name, same,
          Bools.left(Declared.is_record(after),
            Bool.not(Declared.has(next, Declared.names(after))), first),
          Bools.right(Declared.proper(of), Declared.proper(after), second),
          Bools.neither_right(String.eq(name, next),
            Declared.has(name, Declared.names(after)), free)))
    case S.Str{}:
      Empty.absurd({Quick.read(S.Str{}, [Value.JObj{others}])
        == Quick.read(S.Str{}, [Value.JObj{Value.JPair{key, val, others}}])
        : Maybe<&2, List<&2, S.Of(S.Str{})>>}, Bools.impossible(record))
    case S.One{names}:
      Empty.absurd({Quick.read(S.One{names}, [Value.JObj{others}])
        == Quick.read(S.One{names}, [Value.JObj{Value.JPair{key, val, others}}])
        : Maybe<&2, List<&2, S.Of(S.One{names})>>}, Bools.impossible(record))
    case S.Whole{low, high}:
      Empty.absurd({Quick.read(S.Whole{low, high}, [Value.JObj{others}])
        == Quick.read(S.Whole{low, high}, [Value.JObj{Value.JPair{key, val, others}}])
        : Maybe<&2, List<&2, S.Of(S.Whole{low, high})>>}, Bools.impossible(record))
    case S.Signed{low, high}:
      Empty.absurd({Quick.read(S.Signed{low, high}, [Value.JObj{others}])
        == Quick.read(S.Signed{low, high}, [Value.JObj{Value.JPair{key, val, others}}])
        : Maybe<&2, List<&2, S.Of(S.Signed{low, high})>>}, Bools.impossible(record))
    case S.Dec{}:
      Empty.absurd({Quick.read(S.Dec{}, [Value.JObj{others}])
        == Quick.read(S.Dec{}, [Value.JObj{Value.JPair{key, val, others}}])
        : Maybe<&2, List<&2, S.Of(S.Dec{})>>}, Bools.impossible(record))
    case S.Flag{}:
      Empty.absurd({Quick.read(S.Flag{}, [Value.JObj{others}])
        == Quick.read(S.Flag{}, [Value.JObj{Value.JPair{key, val, others}}])
        : Maybe<&2, List<&2, S.Of(S.Flag{})>>}, Bools.impossible(record))
    case S.Many{of}:
      Empty.absurd({Quick.read(S.Many{of}, [Value.JObj{others}])
        == Quick.read(S.Many{of}, [Value.JObj{Value.JPair{key, val, others}}])
        : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(record))
    case S.Opt{of}:
      Empty.absurd({Quick.read(S.Opt{of}, [Value.JObj{others}])
        == Quick.read(S.Opt{of}, [Value.JObj{Value.JPair{key, val, others}}])
        : Maybe<&2, List<&2, S.Of(S.Opt{of})>>}, Bools.impossible(record))
    case S.Named{n, of}:
      Empty.absurd({Quick.read(S.Named{n, of}, [Value.JObj{others}])
        == Quick.read(S.Named{n, of}, [Value.JObj{Value.JPair{key, val, others}}])
        : Maybe<&2, List<&2, S.Of(S.Named{n, of})>>}, Bools.impossible(record))
    case S.Obj{}:
      Empty.absurd({Quick.read(S.Obj{}, [Value.JObj{others}])
        == Quick.read(S.Obj{}, [Value.JObj{Value.JPair{key, val, others}}])
        : Maybe<&2, List<&2, S.Of(S.Obj{})>>}, Bools.impossible(record))
    case S.Any{}:
      Empty.absurd({Quick.read(S.Any{}, [Value.JObj{others}])
        == Quick.read(S.Any{}, [Value.JObj{Value.JPair{key, val, others}}])
        : Maybe<&2, List<&2, S.Of(S.Any{})>>}, Bools.impossible(record))

# the first member, once it is known whether it has the name
law left_on:
  for same: Bool
  for +rest: S.Shape
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  for +hh: {Value.find.eq(key, name) == same : Bool}
  for +record: {Declared.is_record(rest) == True{} : Bool}
  for +proper: {Declared.proper(rest) == True{} : Bool}
  for +free: {Declared.has(name, Declared.names(rest)) == False{} : Bool}
  {Quick.read(rest, [Bool.pick(Value.Json, same, Value.JObj{others},
      Value.JObj{Value.JPair{key, val, others}})])
    == Quick.read(rest, [Value.JObj{Value.JPair{key, val, others}}])
    : Maybe<&2, List<&2, S.Of(rest)>>}

# by the cases of same, with past and Text.text_equal
def left_on(same, rest, key, val, others, name, hh, record, proper, free):
  match same:
    case True{}:
      +spelt = {Equal.trans(Bool, String.eq(key, name),
        Value.find.eq(key, name), True{},
        Equal.sym(Bool, Value.find.eq(key, name), String.eq(key, name),
          Text.find_as_text(key, name)), hh)
        : {String.eq(key, name) == True{} : Bool}}
      past(rest, key, val, others, name, Text.text_equal(key, name, spelt),
        record, proper, free)
    case False{}:
      {==}

# the fields after one are read the same from what is left for them
law left_same:
  for value: Value.Json
  for +rest: S.Shape
  for +name: String
  for +record: {Declared.is_record(rest) == True{} : Bool}
  for +proper: {Declared.proper(rest) == True{} : Bool}
  for +free: {Declared.has(name, Declared.names(rest)) == False{} : Bool}
  {Quick.read(rest, [left(value, name)]) == Quick.read(rest, [value])
    : Maybe<&2, List<&2, S.Of(rest)>>}

# by the cases of value, with left_on
def left_same(value, rest, name, record, proper, free):
  match value:
    case Value.JObj{members}:
      match members:
        case Value.JPair{+key, +val, +others}:
          left_on(Value.find.eq(key, name), rest, key, val, others, name, {==},
            record, proper, free)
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
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# --- a record ---

# read member by member, or by looking each field up: the same is read
law turns_same:
  for +shape: S.Shape
  for +values: List<&2, Value.Json>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  {Quick.read.turns(shape, values) == Quick.read(shape, values)
    : Maybe<&2, List<&2, S.Of(shape)>>}

# by induction on shape and values, with turn_is and left_same
def turns_same(shape, values, proper):
  match shape values:
    case S.Str{} Nil{}:
      {==}
    case S.One{names} Nil{}:
      {==}
    case S.Whole{low, high} Nil{}:
      {==}
    case S.Signed{low, high} Nil{}:
      {==}
    case S.Dec{} Nil{}:
      {==}
    case S.Flag{} Nil{}:
      {==}
    case S.Many{of} Nil{}:
      {==}
    case S.Opt{of} Nil{}:
      {==}
    case S.Named{name, of} Nil{}:
      {==}
    case S.Obj{} Nil{}:
      {==}
    case S.Any{} Nil{}:
      {==}
    case S.End{} Nil{}:
      {==}
    case S.Row{name, says, presence, of, rest} Nil{}:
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
    case S.Obj{} Con{_, _}:
      {==}
    case S.Any{} Con{_, _}:
      {==}
    case S.End{} Con{_, _}:
      {==}
    case S.Many{+of} Con{value, +more}:
      match value:
        case Value.JArr{+cells}:
          +inner = {Json.items(Value.JArr{cells}) : List<&2, Value.Json>}
          %turns_same(of, inner, proper) :
            {Quick.read.turns(S.Many{of}, Value.JArr{cells} <> more)
              == Quick.cons(List<&2, S.Of(of)>, _, Quick.read(S.Many{of}, more))
              : Maybe<&2, List<&2, S.Of(S.Many{of})>>}
          %turns_same(S.Many{of}, more, proper) :
            {Quick.read.turns(S.Many{of}, Value.JArr{cells} <> more)
              == Quick.cons(List<&2, S.Of(of)>, Quick.read.turns(of, inner), _)
              : Maybe<&2, List<&2, S.Of(S.Many{of})>>}
          {==}
        case Value.JNull{}:
          {==}
        case Value.JBool{_}:
          {==}
        case Value.JNum{_}:
          {==}
        case Value.JStr{_}:
          {==}
        case Value.JObj{_}:
          {==}
        case Value.JNil{}:
          {==}
        case Value.JCons{_, _}:
          {==}
        case Value.JPair{_, _, _}:
          {==}
        case Value.JSpan{_, _}:
          {==}
        case Value.JBind{_, _, _, _}:
          {==}
    case S.Opt{+of} Con{+value, +more}:
      +inner = {Quick.unless.null(value) : List<&2, Value.Json>}
      %turns_same(of, inner, proper) :
        {Quick.read.turns(S.Opt{of}, value <> more)
          == Quick.cons(Maybe<&2, S.Of(of)>, Quick.perhaps(S.Of(of), _),
            Quick.read(S.Opt{of}, more))
          : Maybe<&2, List<&2, S.Of(S.Opt{of})>>}
      %turns_same(S.Opt{of}, more, proper) :
        {Quick.read.turns(S.Opt{of}, value <> more)
          == Quick.cons(Maybe<&2, S.Of(of)>,
            Quick.perhaps(S.Of(of), Quick.read.turns(of, inner)), _)
          : Maybe<&2, List<&2, S.Of(S.Opt{of})>>}
      {==}
    case S.Named{+name, +of} Con{+value, +more}:
      %turns_same(of, [value], proper) :
        {Quick.read.turns(S.Named{name, of}, value <> more)
          == Quick.cons(S.Of(of), Quick.first(S.Of(of), _),
            Quick.read(S.Named{name, of}, more))
          : Maybe<&2, List<&2, S.Of(S.Named{name, of})>>}
      %turns_same(S.Named{name, of}, more, proper) :
        {Quick.read.turns(S.Named{name, of}, value <> more)
          == Quick.cons(S.Of(of),
            Quick.first(S.Of(of), Quick.read.turns(of, [value])), _)
          : Maybe<&2, List<&2, S.Of(S.Named{name, of})>>}
      {==}
    case S.Row{+name, +says, +presence, +of, +rest} Con{+value, +more}:
      +own = {Bool.and(Declared.is_record(rest),
        Bool.not(Declared.has(name, Declared.names(rest)))) : Bool}
      +inner = {Bool.and(Declared.proper(of), Declared.proper(rest)) : Bool}
      +first = Bools.left(own, inner, proper)
      +second = Bools.right(own, inner, proper)
      +record = Bools.left(Declared.is_record(rest),
        Bool.not(Declared.has(name, Declared.names(rest))), first)
      +free = Bools.not_true(Declared.has(name, Declared.names(rest)),
        Bools.right(Declared.is_record(rest),
          Bool.not(Declared.has(name, Declared.names(rest))), first))
      +below = Bools.right(Declared.proper(of), Declared.proper(rest), second)
      +got = {Check.member(value, name) : Maybe<&2, Value.Json>}
      +after = {left(value, name) : Value.Json}
      %Equal.sym(Quick.Found(), Quick.turn(value, name), (got, after),
          turn_is(value, name)) :
        {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          Quick.apart(
            Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)),
              _ => S.Of(rest)>>,
            _,
            found => kept => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
              Quick.held(presence, S.Of(of),
                Quick.read.turns(of, Quick.given(presence, found))),
              Quick.first(S.Of(rest), Quick.read.turns(rest, [kept])))),
          Quick.read.turns(S.Row{name, says, presence, of, rest}, more))
          == Quick.read(S.Row{name, says, presence, of, rest}, value <> more)
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>,
          Quick.read.turns(of, Quick.given(presence, got)),
          Quick.read(of, Quick.given(presence, got)),
          turns_same(of, Quick.given(presence, got),
            Bools.left(Declared.proper(of), Declared.proper(rest), second))) :
        {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of), _),
            Quick.first(S.Of(rest), Quick.read.turns(rest, [after]))),
          Quick.read.turns(S.Row{name, says, presence, of, rest}, more))
          == Quick.read(S.Row{name, says, presence, of, rest}, value <> more)
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(rest)>>,
          Quick.read.turns(rest, [after]), Quick.read(rest, [value]),
          Equal.trans(Maybe<&2, List<&2, S.Of(rest)>>,
            Quick.read.turns(rest, [after]), Quick.read(rest, [after]),
            Quick.read(rest, [value]), turns_same(rest, [after], below),
            left_same(value, rest, name, record, below, free))) :
        {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of),
              Quick.read(of, Quick.given(presence, got))),
            Quick.first(S.Of(rest), _)),
          Quick.read.turns(S.Row{name, says, presence, of, rest}, more))
          == Quick.read(S.Row{name, says, presence, of, rest}, value <> more)
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      %turns_same(S.Row{name, says, presence, of, rest}, more, proper) :
        {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of),
              Quick.read(of, Quick.given(presence, got))),
            Quick.first(S.Of(rest), Quick.read(rest, [value]))),
          Quick.read.turns(S.Row{name, says, presence, of, rest}, more))
          == Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of),
              Quick.read(of, Quick.given(presence, got))),
            Quick.first(S.Of(rest), Quick.read(rest, [value]))),
          _)
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      {==}

# and so whichever way it is read
law read_by_same:
  for by: Bool
  for +shape: S.Shape
  for +values: List<&2, Value.Json>
  for +hh: {Declared.proper(shape) == by : Bool}
  {Quick.read.by(by, shape, values) == Quick.read(shape, values)
    : Maybe<&2, List<&2, S.Of(shape)>>}

# by the cases of by, with turns_same
def read_by_same(by, shape, values, hh):
  match by:
    case True{}:
      turns_same(shape, values, hh)
    case False{}:
      {==}
