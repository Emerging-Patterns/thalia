# JSON read as a declared value without keeping what an error would be told
# with, for JSON that fits as it is. What it doesn't take is left to check.bend,
# which tells what is wrong, or takes a text that holds a number: the two are
# one reading (laws/QuickReadingIsReading.bend).
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./facts/defs/values.bend as Values
import ./number.bend as N
import ./form.bend as Form
import ./shape.bend as S
import ./check.bend as Check
import ./declared.bend as Declared
import ./dict.bend as Dict
import ./flat.bend as Flat

# --- what was read, or nothing ---

# this, when it is so
def when(-A: Data, holds: Bool, got: Maybe<&2, A>) -> Maybe<&2, A>:
  match holds:
    case True{}:
      got
    case False{}:
      None{}

# a value before others, when all were read
def cons(
  -A: Data,
  one: Maybe<&2, A>,
  more: Maybe<&2, List<&2, A>>
) -> Maybe<&2, List<&2, A>>:
  match one more:
    case Some{one} Some{more}:
      Some{one <> more}
    case _ _:
      None{}

# two values, when both were read
def both(
  -A: Data,
  -B: Data,
  one: Maybe<&2, A>,
  two: Maybe<&2, B>
) -> Maybe<&2, Sigma<&2, &2, A, _ => B>>:
  match one two:
    case Some{one} Some{two}:
      Some{(one, two)}
    case _ _:
      None{}

# the one value there is
def first(-A: Data, got: Maybe<&2, List<&2, A>>) -> Maybe<&2, A>:
  match got:
    case Some{Con{one, Nil{}}}:
      Some{one}
    case _:
      None{}

# the one value there may be
def perhaps(
  -A: Data,
  got: Maybe<&2, List<&2, A>>
) -> Maybe<&2, Maybe<&2, A>>:
  match got:
    case Some{Nil{}}:
      Some{None{}}
    case Some{Con{one, Nil{}}}:
      Some{Some{one}}
    case _:
      None{}

# a field's value
def held(
  presence: S.Presence,
  -A: Data,
  got: Maybe<&2, List<&2, A>>
) -> Maybe<&2, S.Held(presence, A)>:
  match presence:
    case S.Optional{}:
      perhaps(A, got)
    case S.Needed{}:
      first(A, got)
    case S.Or{_}:
      first(A, got)
    case S.Omittable{}:
      perhaps(A, got)

# --- single values ---

# a text that is one of these names
def one(names: List<&2, String>, txt: Maybe<&2, String>) -> Maybe<&2, String>:
  match txt:
    case None{}:
      None{}
    case Some{+txt}:
      when(String, List.contains(~String, ~String.eq, names, txt), Some{txt})

# a text that is of a form
def formed(form: Form.Form, txt: Maybe<&2, String>) -> Maybe<&2, String>:
  match txt:
    case None{}:
      None{}
    case Some{+txt}:
      when(String, Form.holds(form, txt), Some{txt})

def whole.of(
  low: U32,
  high: Maybe<&2, U32>,
  count: N.Count
) -> Maybe<&2, U32>:
  match count:
    case N.Is{N.Plus{+value}}:
      when(U32, Bool.and(Bool.not(U32.is_lt(value, low)),  # noqa: S012 as check.bend asks it
        Values.under(value, high)), Some{value})
    case _:
      None{}

# a whole number from 0 up, by a number's text
def whole(
  low: U32,
  high: Maybe<&2, U32>,
  num: Maybe<&2, String>
) -> Maybe<&2, U32>:
  match num:
    case None{}:
      None{}
    case Some{raw}:
      whole.of(low, high, N.count(raw))

def signed.of(
  low: Maybe<&2, N.Int>,
  high: Maybe<&2, N.Int>,
  count: N.Count
) -> Maybe<&2, N.Int>:
  match count:
    case N.Is{+value}:
      when(N.Int, Bool.and(Values.int.over(value, low),
        Values.int.under(value, high)), Some{value})
    case _:
      None{}

# a whole number, by a number's text
def signed(
  low: Maybe<&2, N.Int>,
  high: Maybe<&2, N.Int>,
  num: Maybe<&2, String>
) -> Maybe<&2, N.Int>:
  match num:
    case None{}:
      None{}
    case Some{raw}:
      signed.of(low, high, N.count(raw))

def decimal.of(digits: Maybe<&2, String>) -> Maybe<&2, S.Decimal>:
  match digits:
    case None{}:
      None{}
    case Some{digits}:
      Some{S.Decimal{digits}}

# a number by its digits, by a number's text
def decimal(num: Maybe<&2, String>) -> Maybe<&2, S.Decimal>:
  match num:
    case None{}:
      None{}
    case Some{raw}:
      decimal.of(Json.as_num(Json.num(raw)))

# --- a value ---

# what there is to read of a value that may be null
def unless.null(+value: Value.Json) -> List<&2, Value.Json>:
  Bool.pick(List<&2, Value.Json>, Check.is_null(value), Nil{}, [value])

# what of a field there is to read: what was given, or what stands in for it
def given(
  presence: S.Presence,
  got: Maybe<&2, Value.Json>
) -> List<&2, Value.Json>:
  match presence got:
    case S.Optional{} Some{value}:
      unless.null(value)
    case S.Needed{} Some{value}:
      [value]
    case S.Or{_} Some{value}:
      [value]
    case S.Or{value} None{}:
      [value]
    case S.Omittable{} Some{value}:
      [value]
    case S.Omittable{} None{}:
      Nil{}
    case S.Optional{} None{}:
      Nil{}
    case S.Needed{} None{}:
      Nil{}

# what was read, unless there is something to tell
def clean(
  -A: Data,
  errors: List<&2, Value.Json>,
  got: Maybe<&2, A>
) -> Maybe<&2, A>:
  match errors:
    case Nil{}:
      got
    case _:
      None{}

# whether there is no member here
def none(members: List<&2, Dict.Member()>) -> Bool:
  match members:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# each value after its name, when the values were read
def zipped(
  -A: Data,
  names: List<&2, String>,
  got: Maybe<&2, List<&2, A>>
) -> Maybe<&2, List<&2, S.Named.value(A)>>:
  match got:
    case None{}:
      None{}
    case Some{values}:
      Some{S.zip(A, names, values)}

# a map, from what was read of its members' values: an object with no name
# twice, when each of them was read
def map(
  -A: Data,
  value: Value.Json,
  +members: List<&2, Dict.Member()>,
  got: Maybe<&2, List<&2, A>>
) -> Maybe<&2, List<&2, S.Named.value(A)>>:
  when(List<&2, S.Named.value(A)>, Bool.and(Json.is_obj(value), none(Dict.twice(members))),
    zipped(A, S.keys(Value.Json, members), got))

# every value of a list, all of one shape, when each fits as it is (why a list:
# shape.bend, `write`)
def read(
  +shape: S.Shape,
  values: List<&2, Value.Json>
) -> Maybe<&2, List<&2, S.Of(shape)>>:
  match shape values:
    case _ Nil{}:
      Some{Nil{}}
    case S.Str{} Con{value, more}:
      cons(String, Json.as_str(value), read(S.Str{}, more))
    case S.One{+names} Con{value, more}:
      cons(String, one(names, Json.as_str(value)), read(S.One{names}, more))
    case S.Formed{+form} Con{value, more}:
      cons(String, formed(form, Json.as_str(value)), read(S.Formed{form}, more))
    case S.Whole{+low, +high} Con{value, more}:
      cons(U32, whole(low, high, Json.as_num(value)),
        read(S.Whole{low, high}, more))
    case S.Signed{+low, +high} Con{value, more}:
      cons(N.Int, signed(low, high, Json.as_num(value)),
        read(S.Signed{low, high}, more))
    case S.Dec{} Con{value, more}:
      cons(S.Decimal, decimal(Json.as_num(value)), read(S.Dec{}, more))
    case S.Flag{} Con{value, more}:
      cons(Bool, Json.as_bool(value), read(S.Flag{}, more))
    case S.Dict{+of} Con{+value, more}:
      cons(List<&2, S.Named.value(S.Of(of))>, map(S.Of(of), value, Json.members(value),
        read(of, S.items(Value.Json, Json.members(value)))), read(S.Dict{of}, more))
    case S.Obj{} Con{+value, more}:
      cons(Value.Json, when(Value.Json, Json.is_obj(value), Some{value}),
        read(S.Obj{}, more))
    case S.Any{} Con{value, more}:
      cons(Value.Json, Some{value}, read(S.Any{}, more))
    case S.Many{+of} Con{+value, more}:
      cons(List<&2, S.Of(of)>, when(List<&2, S.Of(of)>, Json.is_arr(value),
        read(of, Json.items(value))), read(S.Many{of}, more))
    case S.Opt{+of} Con{value, more}:
      cons(Maybe<&2, S.Of(of)>, perhaps(S.Of(of), read(of, unless.null(value))),
        read(S.Opt{of}, more))
    case S.Named{+name, +of} Con{value, more}:
      cons(S.Of(of), first(S.Of(of), read(of, [value])),
        read(S.Named{name, of}, more))
    case S.Strict{+of} Con{+value, more}:
      cons(S.Of(of), when(S.Of(of), Check.known(value, Declared.names(of)), first(S.Of(of), read(of, [value]))),
        read(S.Strict{of}, more))
    case S.End{} Con{value, more}:
      cons(Unit, when(Unit, Json.is_obj(value), Some{Unit{}}),
        read(S.End{}, more))
    case S.Row{+name, +says, +presence, +of, +rest} Con{+value, more}:
      cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          Check.repeated(Nil{}, value, name),
          both(S.Held(presence, S.Of(of)), S.Of(rest),
            held(presence, S.Of(of),
              read(of, given(S.sent(presence, of), Check.member(value, name)))),
            first(S.Of(rest), read(rest, [value])))),
        read(S.Row{name, says, presence, of, rest}, more))

# --- a record's members in turn ---

# a field's value in an object, and what the fields after it are read from
def Found() -> Data:
  Sigma<&2, &2, Maybe<&2, Value.Json>, _ => Value.Json>

# a member before those left of the others
def keep(key: String, val: Value.Json, found: Found()) -> Found():
  match found:
    case Tuple{got, Value.JObj{others}}:
      (got, Value.JObj{Value.JPair{key, val, others}})
    case found:
      found

# a member's value and the others when it has the name looked for, else what
# the others give
def taken.on(
  same: Bool,
  val: Value.Json,
  others: Value.Json,
  other: Unit -> Found()
) -> Found():
  match same:
    case True{}:
      (Some{val}, Value.JObj{others})
    case False{}:
      other(Unit{})

# the first member of a name, and the members without it. Both parsers make
# pairs: a member of another kind, and those after it, are looked in and left
def taken(members: Value.Json, +name: String) -> Found():
  match members:
    case Value.JPair{+key, +val, +others}:
      taken.on(Value.find.eq(key, name), val, others,
        _u => keep(key, val, taken(others, name)))
    case +other:
      (Check.member.in(other, name), Value.JObj{other})

# `turn`, by whether the first member has the name: when it has, nothing is made
# but what is found
def turn.on(
  same: Bool,
  key: String,
  val: Value.Json,
  others: Value.Json,
  name: String
) -> Found():
  match same:
    case True{}:
      (Some{val}, Value.JObj{others})
    case False{}:
      keep(key, val, taken(others, name))

# the field of a name in a value, and the value without it. An object mostly has
# its members in the order of the fields, so it is mostly the first one
def turn(value: Value.Json, +name: String) -> Found():
  match value:
    case Value.JObj{Value.JPair{+key, val, others}}:
      turn.on(Value.find.eq(key, name), key, val, others, name)
    case Value.JObj{members}:
      taken(members, name)
    case +other:
      (None{}, other)

# whether none of these members has one of these names
def untouched(members: Value.Json, +names: List<&2, String>) -> Bool:
  match members:
    case Value.JPair{key, _, more}:
      Bool.and(Bool.not(Declared.has(key, names)), untouched(more, names))
    case Value.JNil{}:
      True{}
    case _:
      False{}

# whether what is left of an object, after the fields of a record were taken out
# of it, shows that none of them was in it twice
def spent(value: Value.Json, record: S.Shape) -> Bool:
  match value:
    case Value.JObj{Value.JNil{}}:
      True{}
    case Value.JObj{members}:
      untouched(members, Declared.names(record))
    case _:
      False{}

# what is made of what was found
def apart(
  -R: Data,
  found: Found(),
  go: Maybe<&2, Value.Json> -> Value.Json -> R
) -> R:
  match found:
    case Tuple{got, rest}:
      go(got)(rest)

# as `read`, of a shape that is declared right: each field of a record is taken
# out of its object, and an array's values are read without keeping the array.
# `record` is the shape of the record that is being read: what is left of the
# object at its end is judged by the record's names (`spent`)
def read.turns(
  +shape: S.Shape,
  values: List<&2, Value.Json>,
  +record: S.Shape
) -> Maybe<&2, List<&2, S.Of(shape)>>:
  match shape values:
    case _ Nil{}:
      Some{Nil{}}
    case S.Many{+of} Con{Value.JArr{cells}, more}:
      cons(List<&2, S.Of(of)>, read.turns(of, Json.items(Value.JArr{cells}), of),
        read.turns(S.Many{of}, more, record))
    case S.Many{_} Con{_, _}:
      None{}
    case S.Opt{+of} Con{value, more}:
      cons(Maybe<&2, S.Of(of)>,
        perhaps(S.Of(of), read.turns(of, unless.null(value), of)),
        read.turns(S.Opt{of}, more, record))
    case S.Named{+name, +of} Con{value, more}:
      cons(S.Of(of), first(S.Of(of), read.turns(of, [value], of)),
        read.turns(S.Named{name, of}, more, record))
    case S.Row{+name, +says, +presence, +of, +rest} Con{value, more}:
      cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        apart(Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>,
          turn(value, name),
          got => left => both(S.Held(presence, S.Of(of)), S.Of(rest),
            held(presence, S.Of(of), read.turns(of, given(S.sent(presence, of), got), of)),
            first(S.Of(rest), read.turns(rest, [left], record)))),
        read.turns(S.Row{name, says, presence, of, rest}, more, record))
    case S.End{} Con{value, more}:
      cons(Unit, when(Unit, spent(value, record), Some{Unit{}}),
        read.turns(S.End{}, more, record))
    case shape values:
      read(shape, values)

# `read`, in turns when the shape is declared right
def read.by(
  proper: Bool,
  +shape: S.Shape,
  values: List<&2, Value.Json>
) -> Maybe<&2, List<&2, S.Of(shape)>>:
  match proper:
    case True{}:
      read.turns(shape, values, shape)
    case False{}:
      read(shape, values)

# --- the same as loops ---

# one value read, added to those read so far, which are the last first
def pushed(
  -A: Data,
  one: Maybe<&2, A>,
  done: Maybe<&2, List<&2, A>>
) -> Maybe<&2, List<&2, A>>:
  match one done:
    case Some{one} Some{before}:
      Some{one <> before}
    case _ _:
      None{}

# all that was read, in the order of the values
def finished(-A: Data, done: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match done:
    case Some{values}:
      Some{List.reverse(&2, A, values)}
    case None{}:
      None{}

# as `zipped`
def named(
  -A: Data,
  names: List<&2, String>,
  got: Maybe<&2, List<&2, A>>
) -> Maybe<&2, List<&2, S.Named.value(A)>>:
  match got:
    case None{}:
      None{}
    case Some{values}:
      Some{Flat.zip(A, names, values, Nil{})}

# a map, from what was read of its members' values: as `map`
def mapped(
  -A: Data,
  value: Value.Json,
  +members: List<&2, Dict.Member()>,
  got: Maybe<&2, List<&2, A>>
) -> Maybe<&2, List<&2, S.Named.value(A)>>:
  when(List<&2, S.Named.value(A)>, Bool.and(Json.is_obj(value), none(Dict.twice(members))),
    named(A, Flat.keys(members, Nil{}), got))

# as `read`: each value read by itself and added to those before
def read.loop(  # noqa: S010 one case a shape
  +shape: S.Shape,
  values: List<&2, Value.Json>,
  done: Maybe<&2, List<&2, S.Of(shape)>>
) -> Maybe<&2, List<&2, S.Of(shape)>>:
  match shape values:
    case _ Nil{}:
      finished(S.Of(shape), done)
    case S.Str{} Con{value, more}:
      read.loop(S.Str{}, more, pushed(String, Json.as_str(value), done))
    case S.One{+names} Con{value, more}:
      read.loop(S.One{names}, more, pushed(String, one(names, Json.as_str(value)), done))
    case S.Formed{+form} Con{value, more}:
      read.loop(S.Formed{form}, more, pushed(String, formed(form, Json.as_str(value)), done))
    case S.Whole{+low, +high} Con{value, more}:
      read.loop(S.Whole{low, high}, more, pushed(U32, whole(low, high, Json.as_num(value)), done))
    case S.Signed{+low, +high} Con{value, more}:
      read.loop(S.Signed{low, high}, more, pushed(N.Int, signed(low, high, Json.as_num(value)), done))
    case S.Dec{} Con{value, more}:
      read.loop(S.Dec{}, more, pushed(S.Decimal, decimal(Json.as_num(value)), done))
    case S.Flag{} Con{value, more}:
      read.loop(S.Flag{}, more, pushed(Bool, Json.as_bool(value), done))
    case S.Dict{+of} Con{+value, more}:
      +members = {Json.members(value) : List<&2, Dict.Member()>}
      read.loop(S.Dict{of}, more, pushed(List<&2, S.Named.value(S.Of(of))>, mapped(S.Of(of), value, members,
        read.loop(of, Flat.values(Value.Json, members, Nil{}), Some{Nil{}})), done))
    case S.Obj{} Con{+value, more}:
      read.loop(S.Obj{}, more, pushed(Value.Json, when(Value.Json, Json.is_obj(value), Some{value}), done))
    case S.Any{} Con{value, more}:
      read.loop(S.Any{}, more, pushed(Value.Json, Some{value}, done))
    case S.Many{+of} Con{+value, more}:
      read.loop(S.Many{of}, more, pushed(List<&2, S.Of(of)>, when(List<&2, S.Of(of)>, Json.is_arr(value),
        read.loop(of, Json.items(value), Some{Nil{}})), done))
    case S.Opt{+of} Con{value, more}:
      read.loop(S.Opt{of}, more, pushed(Maybe<&2, S.Of(of)>,
        perhaps(S.Of(of), read.loop(of, unless.null(value), Some{Nil{}})), done))
    case S.Named{+name, +of} Con{value, more}:
      read.loop(S.Named{name, of}, more, pushed(S.Of(of), first(S.Of(of), read.loop(of, [value], Some{Nil{}})), done))
    case S.Strict{+of} Con{+value, more}:
      read.loop(S.Strict{of}, more, pushed(S.Of(of), when(S.Of(of), Flat.known(value, Declared.names(of)),
        first(S.Of(of), read.loop(of, [value], Some{Nil{}}))), done))
    case S.End{} Con{value, more}:
      read.loop(S.End{}, more, pushed(Unit, when(Unit, Json.is_obj(value), Some{Unit{}}), done))
    case S.Row{+name, +says, +presence, +of, +rest} Con{+value, more}:
      read.loop(S.Row{name, says, presence, of, rest}, more, pushed(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          Check.repeated(Nil{}, value, name),
          both(S.Held(presence, S.Of(of)), S.Of(rest),
            held(presence, S.Of(of),
              read.loop(of, given(S.sent(presence, of), Check.member(value, name)), Some{Nil{}})),
            first(S.Of(rest), read.loop(rest, [value], Some{Nil{}})))),
        done))

# --- a record's members in turn, as loops ---

# the members passed, the last first, put back before those left
def rebuilt(passed: List<&2, Sigma<&2, &2, String, _ => Value.Json>>, members: Value.Json) -> Value.Json:
  match passed:
    case Nil{}:
      members
    case Con{Tuple{key, val}, more}:
      rebuilt(more, Value.JPair{key, val, members})

# `taken.on`, with the members passed put back only when it has the name
def taken.hit(
  same: Bool,
  val: Value.Json,
  others: Value.Json,
  passed: List<&2, Sigma<&2, &2, String, _ => Value.Json>>,
  other: Unit -> Found()
) -> Found():
  match same:
    case True{}:
      (Some{val}, Value.JObj{rebuilt(passed, others)})
    case False{}:
      other(Unit{})

# as `taken`, with the members passed
def taken.loop(
  members: Value.Json,
  +name: String,
  +passed: List<&2, Sigma<&2, &2, String, _ => Value.Json>>
) -> Found():
  match members:
    case Value.JPair{+key, +val, +others}:
      taken.hit(Value.find.eq(key, name), val, others, passed,
        _u => taken.loop(others, name, (key, val) <> passed))
    case +other:
      (Check.member.in(other, name), Value.JObj{rebuilt(passed, other)})

# as `turn.on`
def turn.loop.on(
  same: Bool,
  key: String,
  val: Value.Json,
  others: Value.Json,
  name: String
) -> Found():
  match same:
    case True{}:
      (Some{val}, Value.JObj{others})
    case False{}:
      taken.loop(others, name, [(key, val)])

# as `turn`
def turn.loop(value: Value.Json, +name: String) -> Found():
  match value:
    case Value.JObj{Value.JPair{+key, val, others}}:
      turn.loop.on(Value.find.eq(key, name), key, val, others, name)
    case Value.JObj{members}:
      taken.loop(members, name, Nil{})
    case +other:
      (None{}, other)

# as `untouched`, stopping at the first that has one of the names
def untouched.loop(members: Value.Json, +names: List<&2, String>, so: Bool) -> Bool:
  match members so:
    case _ False{}:
      False{}
    case Value.JPair{key, _, more} True{}:
      untouched.loop(more, names, Bool.not(Declared.has(key, names)))
    case Value.JNil{} True{}:
      True{}
    case _ True{}:
      False{}

# as `spent`
def spent.loop(value: Value.Json, record: S.Shape) -> Bool:
  match value:
    case Value.JObj{Value.JNil{}}:
      True{}
    case Value.JObj{members}:
      untouched.loop(members, Declared.names(record), True{})
    case _:
      False{}

# as `read.turns`
def turns.loop(
  +shape: S.Shape,
  values: List<&2, Value.Json>,
  +record: S.Shape,
  done: Maybe<&2, List<&2, S.Of(shape)>>
) -> Maybe<&2, List<&2, S.Of(shape)>>:
  match shape values:
    case _ Nil{}:
      finished(S.Of(shape), done)
    case S.Many{+of} Con{Value.JArr{cells}, more}:
      turns.loop(S.Many{of}, more, record, pushed(List<&2, S.Of(of)>,
        turns.loop(of, Json.items(Value.JArr{cells}), of, Some{Nil{}}), done))
    case S.Many{_} Con{_, _}:
      None{}
    case S.Opt{+of} Con{value, more}:
      turns.loop(S.Opt{of}, more, record, pushed(Maybe<&2, S.Of(of)>,
        perhaps(S.Of(of), turns.loop(of, unless.null(value), of, Some{Nil{}})), done))
    case S.Named{+name, +of} Con{value, more}:
      turns.loop(S.Named{name, of}, more, record, pushed(S.Of(of),
        first(S.Of(of), turns.loop(of, [value], of, Some{Nil{}})), done))
    case S.Row{+name, +says, +presence, +of, +rest} Con{value, more}:
      turns.loop(S.Row{name, says, presence, of, rest}, more, record, pushed(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        apart(Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>,
          turn.loop(value, name),
          got => left => both(S.Held(presence, S.Of(of)), S.Of(rest),
            held(presence, S.Of(of), turns.loop(of, given(S.sent(presence, of), got), of, Some{Nil{}})),
            first(S.Of(rest), turns.loop(rest, [left], record, Some{Nil{}})))),
        done))
    case S.End{} Con{value, more}:
      turns.loop(S.End{}, more, record, pushed(Unit, when(Unit, spent.loop(value, record), Some{Unit{}}), done))
    case shape values:
      read.loop(shape, values, done)

# `read.by`, as a loop
def by.loop(
  proper: Bool,
  +shape: S.Shape,
  values: List<&2, Value.Json>
) -> Maybe<&2, List<&2, S.Of(shape)>>:
  match proper:
    case True{}:
      turns.loop(shape, values, shape, Some{Nil{}})
    case False{}:
      read.loop(shape, values, Some{Nil{}})

# what was read, or what is read in its place
def else(
  -A: Data,
  got: Maybe<&2, A>,
  other: Unit -> Check.Read<A>
) -> Check.Read<A>:
  match got:
    case Some{value}:
      Check.Good{value}
    case None{}:
      other(Unit{})

# --- the values of a list, one at a time ---

# whether it was read
def good(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      True{}
    case Check.Wrong{_}:
      False{}

# a value read quickly, when that is tried
def quickly(
  try: Bool,
  +of: S.Shape,
  proper: Bool,
  value: Value.Json
) -> Maybe<&2, S.Of(of)>:
  match try:
    case True{}:
      first(S.Of(of), by.loop(proper, of, [value]))
    case False{}:
      None{}

# what was read of a value before those after it, which are tried quickly when
# it was right
def told(  # noqa: L001 only proofs read it
  -A: Data,
  +one: Check.Read<A>,
  rest: Bool -> Check.Read<List<&2, A>>
) -> Check.Read<List<&2, A>>:
  Check.cons(A, one, rest(good(A, one)))

# a value that was read quickly, or else read with the way to it
def item(  # noqa: L001 only proofs read it
  +of: S.Shape,
  got: Maybe<&2, S.Of(of)>,
  value: Value.Json,
  way: List<&2, Value.Json>,
  n: U32,
  rest: Bool -> Check.Read<List<&2, S.Of(of)>>
) -> Check.Read<List<&2, S.Of(of)>>:
  match got:
    case Some{got}:
      Check.cons(S.Of(of), Check.Good{got}, rest(True{}))
    case None{}:
      told(S.Of(of), Check.first(S.Of(of), Check.read(of,
        [Check.At{Json.num(N.digits(n)) <> way, value}])), rest)

# the values of a list, each read quickly if it can be, so that a list with one
# value that is wrong is not all read again. After a value that is wrong the
# next is read the long way at once: `try` changes only what it costs
def items(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +proper: Bool,
  values: List<&2, Value.Json>,
  +way: List<&2, Value.Json>,
  +n: U32,
  try: Bool
) -> Check.Read<List<&2, S.Of(of)>>:
  match values:
    case Nil{}:
      Check.Good{Nil{}}
    case Con{+value, more}:
      item(of, quickly(try, of, proper, value), value, way, n,
        again => items(of, proper, more, way, U32.add(n, 1), again))

# as `item`: what is wrong with a value, or the value
def item.one(
  +of: S.Shape,
  got: Maybe<&2, S.Of(of)>,
  value: Value.Json,
  way: List<&2, Value.Json>,
  n: U32
) -> Check.Read<S.Of(of)>:
  match got:
    case Some{got}:
      Check.Good{got}
    case None{}:
      Check.first(S.Of(of), Flat.read(of, [Check.At{Json.num(N.digits(n)) <> way, value}]))

# whether the value after this one is tried quickly
def item.next(-A: Data, got: Maybe<&2, A>, one: Check.Read<A>) -> Bool:
  match got:
    case Some{_}:
      True{}
    case None{}:
      good(A, one)

# as `items`, as a loop, after those done
def items.loop(
  +of: S.Shape,
  +proper: Bool,
  values: List<&2, Value.Json>,
  +way: List<&2, Value.Json>,
  +n: U32,
  try: Bool,
  done: Check.Read<List<&2, S.Of(of)>>
) -> Check.Read<List<&2, S.Of(of)>>:
  match values:
    case Nil{}:
      Flat.finished(S.Of(of), done)
    case Con{+value, more}:
      +got = quickly(try, of, proper, value)
      +one = item.one(of, got, value, way, n)
      items.loop(of, proper, more, way, U32.add(n, 1), item.next(S.Of(of), got, one),
        Flat.pushed(S.Of(of), one, done))

# a field, all of it read quickly or all of it with what an error is told with
def whole.field(
  +presence: S.Presence,
  +shape: S.Shape,
  way: List<&2, Value.Json>,
  +got: Maybe<&2, Value.Json>,
  input: Value.Json
) -> Check.Read<S.Held(presence, S.Of(shape))>:
  else(S.Held(presence, S.Of(shape)),
    held(presence, S.Of(shape),
      by.loop(Declared.proper(shape), shape, given(S.sent(presence, shape), got))),
    _u => Flat.field(presence, shape, way, got, input))

# a list's field: an array's values one at a time, anything else as a whole
def many(
  array: Bool,
  +presence: S.Presence,
  +of: S.Shape,
  way: List<&2, Value.Json>,
  +value: Value.Json,
  input: Value.Json
) -> Check.Read<S.Held(presence, List<&2, S.Of(of)>)>:
  match array:
    case True{}:
      Check.held(presence, List<&2, S.Of(of)>, Check.cons(List<&2, S.Of(of)>,
        items.loop(of, Declared.proper(of), Json.items(value), way, 0, True{}, Check.Good{Nil{}}),
        Check.Good{Nil{}}))
    case False{}:
      whole.field(presence, S.Many{of}, way, Some{value}, input)

# --- a map's field, one member at a time ---

# a member's value before those already read, when both were
def added(
  -A: Data,
  name: String,
  got: Maybe<&2, A>,
  done: Maybe<&2, List<&2, S.Named.value(A)>>
) -> Maybe<&2, List<&2, S.Named.value(A)>>:
  match got done:
    case Some{value} Some{before}:
      Some{(name, value) <> before}
    case _ _:
      None{}

# each member's value read, after those already read, the last first. It is a
# loop: `read` takes a step of the stack a value, and a client chooses how many
# members there are
def each(
  +of: S.Shape,
  +proper: Bool,
  members: List<&2, Dict.Member()>,
  done: Maybe<&2, List<&2, S.Named.value(S.Of(of))>>
) -> Maybe<&2, List<&2, S.Named.value(S.Of(of))>>:
  match members:
    case Nil{}:
      done
    case Con{Tuple{name, value}, more}:
      each(of, proper, more, added(S.Of(of), name, first(S.Of(of), by.loop(proper, of, [value])), done))

# those read, in their order
def turned(-A: Data, got: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match got:
    case None{}:
      None{}
    case Some{values}:
      Some{List.reverse(&2, A, values)}

# the one value of a list of one
def only(-A: Data, got: Maybe<&2, A>) -> Maybe<&2, List<&2, A>>:
  match got:
    case None{}:
      None{}
    case Some{value}:
      Some{[value]}

# a map, from its members read by `each`: as `map` reads it
def spread(
  -A: Data,
  value: Value.Json,
  +members: List<&2, Dict.Member()>,
  got: Maybe<&2, List<&2, S.Named.value(A)>>
) -> Maybe<&2, List<&2, S.Named.value(A)>>:
  when(List<&2, S.Named.value(A)>, Bool.and(Json.is_obj(value), none(Dict.twice(members))),
    turned(S.Named.value(A), got))

# a map's field: an object's members one at a time, anything else as a whole
def keyed(
  object: Bool,
  +presence: S.Presence,
  +of: S.Shape,
  way: List<&2, Value.Json>,
  +value: Value.Json,
  input: Value.Json
) -> Check.Read<S.Held(presence, S.Of(S.Dict{of}))>:
  match object:
    case True{}:
      else(S.Held(presence, S.Of(S.Dict{of})),
        held(presence, S.Of(S.Dict{of}), only(S.Of(S.Dict{of}), spread(S.Of(of), value, Json.members(value),
          each(of, Declared.proper(of), Json.members(value), Some{Nil{}})))),
        _u => Flat.field(presence, S.Dict{of}, way, Some{value}, input))
    case False{}:
      whole.field(presence, S.Dict{of}, way, Some{value}, input)

# a field, as check.bend's `field` reads it
def field(
  +presence: S.Presence,
  +shape: S.Shape,
  +way: List<&2, Value.Json>,
  +got: Maybe<&2, Value.Json>,
  input: Value.Json
) -> Check.Read<S.Held(presence, S.Of(shape))>:
  match shape got:
    case S.Many{+of} Some{+value}:
      many(Json.is_arr(value), presence, of, way, value, input)
    case S.Dict{+of} Some{+value}:
      keyed(Json.is_obj(value), presence, of, way, value, input)
    case shape got:
      whole.field(presence, shape, way, got, input)

# one value, as check.bend's `read` reads it
def value(
  +shape: S.Shape,
  way: List<&2, Value.Json>,
  +json: Value.Json
) -> Check.Read<S.Of(shape)>:
  else(S.Of(shape),
    first(S.Of(shape), by.loop(Declared.proper(shape), shape, [json])),
    _u => Check.first(S.Of(shape), Flat.read(shape, [Check.At{way, json}])))
