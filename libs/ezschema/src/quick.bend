# JSON read as a declared value without keeping what an error would be told
# with, for JSON that fits as it is. What it doesn't take is left to check.bend,
# which tells what is wrong, or takes a text that holds a number: the two are
# one reading (laws/QuickReadingIsReading.bend).
import Base
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value
import ./facts/defs/values.bend as Values
import ./number.bend as N
import ./shape.bend as S
import ./check.bend as Check
import ./declared.bend as Declared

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

# --- single values ---

# a text that is one of these names
def one(names: List<&2, String>, txt: Maybe<&2, String>) -> Maybe<&2, String>:
  match txt:
    case None{}:
      None{}
    case Some{+txt}:
      when(String, List.contains(~String, ~String.eq, names, txt), Some{txt})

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
    case S.Optional{} None{}:
      Nil{}
    case S.Needed{} None{}:
      Nil{}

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
    case S.End{} Con{value, more}:
      cons(Unit, when(Unit, Json.is_obj(value), Some{Unit{}}),
        read(S.End{}, more))
    case S.Row{+name, +says, +presence, +of, +rest} Con{+value, more}:
      cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        both(S.Held(presence, S.Of(of)), S.Of(rest),
          held(presence, S.Of(of),
            read(of, given(presence, Check.member(value, name)))),
          first(S.Of(rest), read(rest, [value]))),
        read(S.Row{name, says, presence, of, rest}, more))

# --- a record's members in turn ---

# a field's value in an object, and what the fields after it are read from
def Found() -> Data:
  Sigma<&2, &2, Maybe<&2, Value.Json>, _ => Value.Json>

# `turn`, by whether the first member has the name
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
      +all = {Value.JObj{Value.JPair{key, val, others}} : Value.Json}
      (Check.member(all, name), all)

# the field of a name in a value. An object mostly has its members in the order
# of the fields, so when the first one is it, the fields after it are read from
# the others, and the object isn't kept for them
def turn(value: Value.Json, +name: String) -> Found():
  match value:
    case Value.JObj{Value.JPair{+key, val, others}}:
      turn.on(Value.find.eq(key, name), key, val, others, name)
    case +other:
      (Check.member(other, name), other)

# what is made of what was found
def apart(
  -R: Data,
  found: Found(),
  go: Maybe<&2, Value.Json> -> Value.Json -> R
) -> R:
  match found:
    case Tuple{got, rest}:
      go(got)(rest)

# as `read`, of a shape that is declared right: records are read member by
# member, and an array's values without keeping the array
def read.turns(
  +shape: S.Shape,
  values: List<&2, Value.Json>
) -> Maybe<&2, List<&2, S.Of(shape)>>:
  match shape values:
    case _ Nil{}:
      Some{Nil{}}
    case S.Many{+of} Con{Value.JArr{cells}, more}:
      cons(List<&2, S.Of(of)>, read.turns(of, Json.items(Value.JArr{cells})),
        read.turns(S.Many{of}, more))
    case S.Many{_} Con{_, _}:
      None{}
    case S.Opt{+of} Con{value, more}:
      cons(Maybe<&2, S.Of(of)>,
        perhaps(S.Of(of), read.turns(of, unless.null(value))),
        read.turns(S.Opt{of}, more))
    case S.Named{+name, +of} Con{value, more}:
      cons(S.Of(of), first(S.Of(of), read.turns(of, [value])),
        read.turns(S.Named{name, of}, more))
    case S.Row{+name, +says, +presence, +of, +rest} Con{value, more}:
      cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        apart(Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>,
          turn(value, name),
          got => left => both(S.Held(presence, S.Of(of)), S.Of(rest),
            held(presence, S.Of(of), read.turns(of, given(presence, got))),
            first(S.Of(rest), read.turns(rest, [left])))),
        read.turns(S.Row{name, says, presence, of, rest}, more))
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
      read.turns(shape, values)
    case False{}:
      read(shape, values)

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

# a field, as check.bend's `field` reads it
def field(
  +presence: S.Presence,
  +shape: S.Shape,
  way: List<&2, Value.Json>,
  +got: Maybe<&2, Value.Json>,
  input: Value.Json
) -> Check.Read<S.Held(presence, S.Of(shape))>:
  else(S.Held(presence, S.Of(shape)),
    held(presence, S.Of(shape),
      read.by(Declared.proper(shape), shape, given(presence, got))),
    _u => Check.field(presence, shape, way, got, input))

# one value, as check.bend's `read` reads it
def value(
  +shape: S.Shape,
  way: List<&2, Value.Json>,
  +json: Value.Json
) -> Check.Read<S.Of(shape)>:
  else(S.Of(shape),
    first(S.Of(shape), read.by(Declared.proper(shape), shape, [json])),
    _u => Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}])))
