# A single value is read as it was written, wherever it is.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./defs/values.bend as Values
import ../number.bend as N
import ../shape.bend as S
import ../check.bend as Check
import ./bools.bend as Bools
import ./digits.bend as Digits
import ./json_numbers.bend as JsonNumbers
import ../form.bend as Form

# one of the names it may be
law one_good:
  for +names: List<&2, String>
  for +value: String
  for +way: List<&2, Value.Json>
  for +hh: {List.contains(~String, ~String.eq, names, value) == True{} : Bool}
  {Check.one(names, Check.At{way, Json.str(value)}) == Check.Good{value}
    : Check.Read<String>}

# by rewriting one side into the other
def one_good(names, value, way, hh):
  %Equal.sym(Bool, List.contains(~String, ~String.eq, names, value), True{},
    hh) : {Check.unless(String, Bool.not(_),
      _u => Check.none.of(Check.listed(names), Check.At{way, Json.str(value)}),
      Check.Good{value}) == Check.Good{value} : Check.Read<String>}
  {==}

# a whole number, when it is one of either side of 0 as `minus` makes it
law int_back:
  for +value: N.Int
  for +hh: {Values.one_zero(value) == True{} : Bool}
  {N.count(N.show(value)) == N.Is{value} : N.Count}

# by the cases of value, with Digits.plus_back, Digits.minus_back and
# Bools.not_true
def int_back(value, hh):
  match value:
    case N.Plus{+size}:
      Digits.plus_back(size)
    case N.Minus{+size}:
      Equal.trans(N.Count, N.count(N.show(N.Minus{size})), N.Is{N.minus(size)},
        N.Is{N.Minus{size}}, Digits.minus_back(size),
        Equal.cong(Bool, N.Count,
          xx => N.Is{Bool.pick(N.Int, xx, N.Plus{0}, N.Minus{size})},
          U32.is_zero(size), False{}, Bools.not_true(U32.is_zero(size), hh)))

# what a number's JSON is as a whole number
law count_good:
  for +value: N.Int
  for +way: List<&2, Value.Json>
  for +hh: {Values.one_zero(value) == True{} : Bool}
  {Check.count(Check.At{way, Json.num(N.show(value))}) == Check.Good{N.Is{value}}
    : Check.Read<N.Count>}

# from JsonNumbers.as_written, JsonNumbers.int_ok and int_back
def count_good(value, way, hh):
  %Equal.sym(Value.Json, Json.num(N.show(value)), Value.JNum{N.show(value)},
    JsonNumbers.as_written(N.show(value), JsonNumbers.int_ok(value))) :
    {Check.count(Check.At{way, _}) == Check.Good{N.Is{value}}
      : Check.Read<N.Count>}
  %Equal.sym(N.Count, N.count(N.show(value)), N.Is{value},
    int_back(value, hh)) :
    {Check.count.told(Check.count.num(_, N.show(value)),
      _u => Check.fraction(Check.At{way, Value.JNum{N.show(value)}}))
      == Check.Good{N.Is{value}} : Check.Read<N.Count>}
  {==}

# a number that is not above what it may be
law under_good:
  for +high: Maybe<&2, U32>
  for +value: U32
  for +at: Check.At
  for +hh: {Values.under(value, high) == True{} : Bool}
  {Check.under(high, value, at) == Check.Good{value} : Check.Read<U32>}

# by the cases of high, with Bools.not_true
def under_good(high, value, at, hh):
  match high:
    case None{}:
      {==}
    case Some{+most}:
      %Equal.sym(Bool, U32.is_gt(value, most), False{},
        Bools.not_true(U32.is_gt(value, most), hh)) :
        {Check.unless(U32, _, _u => Check.high(U32, N.digits(most), at),
          Check.Good{value}) == Check.Good{value} : Check.Read<U32>}
      {==}

# a number within its bounds, however it was written
law whole_counted:
  for +low: U32
  for +high: Maybe<&2, U32>
  for +value: U32
  for +at: Check.At
  for +counted: {Check.count(at) == Check.Good{N.Is{N.Plus{value}}}
    : Check.Read<N.Count>}
  for +hh: {Bool.and(Bool.not(U32.is_lt(value, low)), Values.under(value, high))
    == True{} : Bool}
  {Check.whole(low, high, at) == Check.Good{value} : Check.Read<U32>}

# from the laws above, one after the other
def whole_counted(low, high, value, at, counted, hh):
  %Equal.sym(Check.Read<N.Count>, Check.count(at),
    Check.Good{N.Is{N.Plus{value}}}, counted) :
    {Check.then(N.Count, U32, _, count => Check.whole.of(low, high, count, at))
      == Check.Good{value} : Check.Read<U32>}
  %Equal.sym(Bool, U32.is_lt(value, low), False{},
    Bools.not_true(U32.is_lt(value, low),
      Bools.left(Bool.not(U32.is_lt(value, low)), Values.under(value, high),
        hh))) :
    {Check.unless(U32, _, _u => Check.low(U32, N.digits(low), at),
      Check.under(high, value, at)) == Check.Good{value} : Check.Read<U32>}
  under_good(high, value, at,
    Bools.right(Bool.not(U32.is_lt(value, low)), Values.under(value, high),
      hh))

# a number within its bounds
law whole_good:
  for +low: U32
  for +high: Maybe<&2, U32>
  for +value: U32
  for +way: List<&2, Value.Json>
  for +hh: {Bool.and(Bool.not(U32.is_lt(value, low)), Values.under(value, high))
    == True{} : Bool}
  {Check.whole(low, high, Check.At{way, Json.num(N.digits(value))})
    == Check.Good{value} : Check.Read<U32>}

# from whole_counted and count_good
def whole_good(low, high, value, way, hh):
  whole_counted(low, high, value, Check.At{way, Json.num(N.digits(value))},
    count_good(N.Plus{value}, way, {==}), hh)

# a whole number that is not above what it may be
law under_int_good:
  for +high: Maybe<&2, N.Int>
  for +value: N.Int
  for +at: Check.At
  for +hh: {Values.int.under(value, high) == True{} : Bool}
  {Check.under.int(high, value, at) == Check.Good{value} : Check.Read<N.Int>}

# by the cases of high, with Bools.not_true
def under_int_good(high, value, at, hh):
  match high:
    case None{}:
      {==}
    case Some{+most}:
      %Equal.sym(Bool, N.less(most, value), False{},
        Bools.not_true(N.less(most, value), hh)) :
        {Check.unless(N.Int, _, _u => Check.high(N.Int, N.show(most), at),
          Check.Good{value}) == Check.Good{value} : Check.Read<N.Int>}
      {==}

# nor below
law within_int_good:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  for +value: N.Int
  for +at: Check.At
  for +hh: {Bool.and(Values.int.over(value, low), Values.int.under(value, high))
    == True{} : Bool}
  {Check.within.int(low, high, value, at) == Check.Good{value}
    : Check.Read<N.Int>}

# by the cases of low
def within_int_good(low, high, value, at, hh):
  match low:
    case None{}:
      under_int_good(high, value, at,
        Bools.right(True{}, Values.int.under(value, high), hh))
    case Some{+least}:
      %Equal.sym(Bool, N.less(value, least), False{},
        Bools.not_true(N.less(value, least),
          Bools.left(Bool.not(N.less(value, least)),
            Values.int.under(value, high), hh))) :
        {Check.unless(N.Int, _, _u => Check.low(N.Int, N.show(least), at),
          Check.under.int(high, value, at)) == Check.Good{value}
          : Check.Read<N.Int>}
      under_int_good(high, value, at,
        Bools.right(Bool.not(N.less(value, least)),
          Values.int.under(value, high), hh))

# a whole number within its bounds, however it was written
law signed_counted:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  for +value: N.Int
  for +at: Check.At
  for +counted: {Check.count(at) == Check.Good{N.Is{value}}
    : Check.Read<N.Count>}
  for +hh: {Bool.and(Values.int.over(value, low), Values.int.under(value, high))
    == True{} : Bool}
  {Check.signed(low, high, at) == Check.Good{value} : Check.Read<N.Int>}

# from within_int_good
def signed_counted(low, high, value, at, counted, hh):
  %Equal.sym(Check.Read<N.Count>, Check.count(at), Check.Good{N.Is{value}},
    counted) :
    {Check.then(N.Count, N.Int, _,
      count => Check.signed.of(low, high, count, at)) == Check.Good{value}
      : Check.Read<N.Int>}
  within_int_good(low, high, value, at, hh)

# a whole number within its bounds
law signed_good:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  for +value: N.Int
  for +way: List<&2, Value.Json>
  for +hh: {Bool.and(Values.int.over(value, low), Values.int.under(value, high))
    == True{} : Bool}
  for +zero: {Values.one_zero(value) == True{} : Bool}
  {Check.signed(low, high, Check.At{way, Json.num(N.show(value))})
    == Check.Good{value} : Check.Read<N.Int>}

# from signed_counted and count_good
def signed_good(low, high, value, way, hh, zero):
  signed_counted(low, high, value, Check.At{way, Json.num(N.show(value))},
    count_good(value, way, zero), hh)

# a number by its digits
law decimal_good:
  for +digits: String
  for +way: List<&2, Value.Json>
  for +hh: {Value.num.ok(digits) == True{} : Bool}
  {Check.decimal(Check.At{way, Json.num(digits)})
    == Check.Good{S.Decimal{digits}} : Check.Read<S.Decimal>}

# from JsonNumbers.as_written
def decimal_good(digits, way, hh):
  +raw = Equal.sym(Value.Json, Json.num(digits), Value.JNum{digits},
    JsonNumbers.as_written(digits, hh))
  %raw : {Check.decimal(Check.At{way, _}) == Check.Good{S.Decimal{digits}}
    : Check.Read<S.Decimal>}
  %raw : {Check.decimal.on(Json.as_num(_), None{},
    Check.At{way, Value.JNum{digits}}) == Check.Good{S.Decimal{digits}}
    : Check.Read<S.Decimal>}
  {==}

# an object
law object_good:
  for +value: Value.Json
  for +way: List<&2, Value.Json>
  for +hh: {Json.is_obj(value) == True{} : Bool}
  {Check.object(Check.At{way, value}) == Check.Good{value}
    : Check.Read<Value.Json>}

# by rewriting one side into the other
def object_good(value, way, hh):
  %Equal.sym(Bool, Json.is_obj(value), True{}, hh) :
    {Check.unless(Value.Json, Bool.not(_),
      _u => Check.refuse(Value.Json, "dict_type", "a valid dictionary",
        Check.At{way, value}), Check.Good{value}) == Check.Good{value}
      : Check.Read<Value.Json>}
  {==}

# a text of its form is taken
def formed_good(
  form: Form.Form,
  +value: String,
  +at: Check.At,
  +fits: {Form.holds(form, value) == True{} : Bool}
) -> {Check.formed.text(form, value, at) == Check.Good{value} : Check.Read<String>}:
  match form:
    case Form.Length{+low, +high}:
      +short = {Bools.left(Bool.not(Form.short(value, low)), Bool.not(Form.long(value, high)), fits)
        : {Bool.not(Form.short(value, low)) == True{} : Bool}}
      +long = {Bools.right(Bool.not(Form.short(value, low)), Bool.not(Form.long(value, high)), fits)
        : {Bool.not(Form.long(value, high)) == True{} : Bool}}
      %Equal.sym(Bool, Form.short(value, low), False{}, Bools.not_true(Form.short(value, low), short)) :
        {Check.unless(String, _, _u => Check.length("string_too_short", "least", "min_length", low, value, at),
          Check.unless(String, Form.long(value, high),
            _u => Check.length("string_too_long", "most", "max_length", high, value, at), Check.Good{value}))
          == Check.Good{value} : Check.Read<String>}
      %Equal.sym(Bool, Form.long(value, high), False{}, Bools.not_true(Form.long(value, high), long)) :
        {Check.unless(String, _, _u => Check.length("string_too_long", "most", "max_length", high, value, at),
          Check.Good{value}) == Check.Good{value} : Check.Read<String>}
      {==}
    case Form.DateTime{}:
      %Equal.sym(Bool, Form.date_time(value), True{}, fits) :
        {Check.unless(String, Bool.not(_),
          _u => Check.refuse(String, "datetime_parsing", "a valid datetime, in RFC 3339 form", at), Check.Good{value})
          == Check.Good{value} : Check.Read<String>}
      {==}
