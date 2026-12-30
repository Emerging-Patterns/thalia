# proofs of laws/TextsAreReadAsNumbers.bend
import Base
import ezjson@1.13.0.0/main.bend as Json
import ezjson@1.13.0.0/src/value.bend as Value
import ../laws/TextsAreReadAsNumbers.bend as Laws
import ../src/facts/defs/values.bend as Values
import ../src/number.bend as N
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/facts/bools.bend as Bools
import ../src/facts/json_numbers.bend as JsonNumbers
import ../src/facts/leaves.bend as Leaves
import ./lemmas/Trims.bend as Trims

# the text of a whole number is counted as it
law text_counted:
  for +value: N.Int
  for +way: List<&2, Value.Json>
  for +one: {Values.one_zero(value) == True{} : Bool}
  {Check.count(Check.At{way, Json.str(N.show(value))}) == Check.Good{N.Is{value}}
    : Check.Read<N.Count>}

def text_counted(value, way, one):
  +at = {Check.At{way, Json.str(N.show(value))} : Check.At}
  %Equal.sym(String, String.trim(N.show(value)), N.show(value),
    Trims.number_kept(value)) :
    {Check.count.told(N.count(_), _u => Check.refuse(N.Count, "int_parsing",
      "a valid integer, unable to parse string as an integer", at))
      == Check.Good{N.Is{value}} : Check.Read<N.Count>}
  %Equal.sym(N.Count, N.count(N.show(value)), N.Is{value},
    Leaves.int_back(value, one)) :
    {Check.count.told(_, _u => Check.refuse(N.Count, "int_parsing",
      "a valid integer, unable to parse string as an integer", at))
      == Check.Good{N.Is{value}} : Check.Read<N.Count>}
  {==}

# a list of one value that was read
law one_read:
  for -A: Data
  for +got: Check.Read<A>
  for +value: A
  for +good: {got == Check.Good{value} : Check.Read<A>}
  {Check.cons(A, got, Check.Good{Nil{}}) == Check.Good{[value]}
    : Check.Read<List<&2, A>>}

def one_read(A, got, value, good):
  Equal.cong(Check.Read<A>, Check.Read<List<&2, A>>,
    xx => Check.cons(A, xx, Check.Good{Nil{}}), got, Check.Good{value}, good)

# a text that is a number is read as it
law decimal_read:
  for +digits: String
  for +at: Check.At
  for +ok: {Value.num.ok(digits) == True{} : Bool}
  for +bare: {String.trim(digits) == digits : String}
  {Check.decimal.on(Check.number.in(Some{digits}), Some{digits}, at)
    == Check.Good{S.Decimal{digits}} : Check.Read<S.Decimal>}

def decimal_read(digits, at, ok, bare):
  %Equal.sym(String, String.trim(digits), digits, bare) :
    {Check.decimal.on(Json.as_num(Json.num(_)), Some{digits}, at)
      == Check.Good{S.Decimal{digits}} : Check.Read<S.Decimal>}
  %Equal.sym(Value.Json, Json.num(digits), Value.JNum{digits},
    JsonNumbers.as_written(digits, ok)) :
    {Check.decimal.on(Json.as_num(_), Some{digits}, at)
      == Check.Good{S.Decimal{digits}} : Check.Read<S.Decimal>}
  {==}

def Laws.whole_text(low, high, value, way, fit):
  +at = {Check.At{way, Json.str(N.digits(value))} : Check.At}
  one_read(U32, Check.whole(low, high, at), value,
    Leaves.whole_counted(low, high, value, at,
      text_counted(N.Plus{value}, way, {==}),
      Bools.left(
        Bool.and(Bool.not(U32.is_lt(value, low)), Values.under(value, high)),
        True{}, fit)))

def Laws.signed_text(low, high, value, way, fit, plain):
  +at = {Check.At{way, Json.str(N.show(value))} : Check.At}
  one_read(N.Int, Check.signed(low, high, at), value,
    Leaves.signed_counted(low, high, value, at,
      text_counted(value, way,
        Bools.left(Values.one_zero(value), True{}, plain)),
      Bools.left(
        Bool.and(Values.int.over(value, low), Values.int.under(value, high)),
        True{}, fit)))

def Laws.decimal_text(digits, way, fit, bare):
  +at = {Check.At{way, Json.str(digits)} : Check.At}
  one_read(S.Decimal, Check.decimal(at), S.Decimal{digits},
    decimal_read(digits, at,
      Bools.left(Value.num.ok(digits), True{}, fit), bare))

def Laws.flag_text(_way):
  ({==}, {==})
