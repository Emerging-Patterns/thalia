# What is read of a single value is within its bounds, or it is told what is
# wrong with it.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./defs/reads.bend as Defs
import ./defs/values.bend as Values
import ../number.bend as N
import ../shape.bend as S
import ../check.bend as Check
import ./bools.bend as Bools
import ./sound.bend as Sound
import ../form.bend as Form

# --- something is told ---

# of a value of another kind
law refuse_told:
  for -A: Data
  for -ok: A -> Bool
  for -kind: String
  for -says: String
  for +at: Check.At
  {Defs.sound(A, ok, Check.refuse(A, kind, says, at)) == True{} : Bool}

# by the cases of at
def refuse_told(A, ok, kind, says, at):
  match at:
    case Check.At{_, _}:
      {==}

# of one that is none of the names
law none_told:
  for -ok: String -> Bool
  for -names: String
  for +at: Check.At
  {Defs.sound(String, ok, Check.none.of(names, at)) == True{} : Bool}

# by the cases of at
def none_told(ok, names, at):
  match at:
    case Check.At{_, _}:
      {==}

# of a number that is too low
law low_told:
  for -A: Data
  for -ok: A -> Bool
  for -bound: String
  for +at: Check.At
  {Defs.sound(A, ok, Check.low(A, bound, at)) == True{} : Bool}

# by the cases of at
def low_told(A, ok, bound, at):
  match at:
    case Check.At{_, _}:
      {==}

# of one that is too high
law high_told:
  for -A: Data
  for -ok: A -> Bool
  for -bound: String
  for +at: Check.At
  {Defs.sound(A, ok, Check.high(A, bound, at)) == True{} : Bool}

# by the cases of at
def high_told(A, ok, bound, at):
  match at:
    case Check.At{_, _}:
      {==}

# what is read unless it is wrong
law unless_sound:
  for -A: Data
  for -ok: A -> Bool
  for +wrong: Bool
  for -why: Unit -> Check.Read<A>
  for -got: Check.Read<A>
  for h1: {Defs.sound(A, ok, why(Unit{})) == True{} : Bool}
  for h2: @+ee: {wrong == False{} : Bool}
    -> {Defs.sound(A, ok, got) == True{} : Bool}
  {Defs.sound(A, ok, Check.unless(A, wrong, why, got)) == True{} : Bool}

# by the cases of wrong
def unless_sound(A, ok, wrong, why, got, h1, h2):
  match wrong:
    case True{}:
      h1
    case False{}:
      h2({==})

# what is not wrong is as it should be
law not_wrong:
  for +aa: Bool
  for +hh: {Bool.not(aa) == False{} : Bool}
  {aa == True{} : Bool}

# by the cases of aa, with Bools.absurd
def not_wrong(aa, hh):
  match aa:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, Bools.absurd(hh))

# what does not hold has its opposite
law so_not:
  for +aa: Bool
  for +hh: {aa == False{} : Bool}
  {Bool.not(aa) == True{} : Bool}

# by rewriting one side into the other
def so_not(aa, hh):
  Equal.cong(Bool, Bool, xx => Bool.not(xx), aa, False{}, hh)

# two that hold do together
law so_both:
  for +aa: Bool
  for +bb: Bool
  for +h1: {aa == True{} : Bool}
  for +h2: {bb == True{} : Bool}
  {Bool.and(aa, bb) == True{} : Bool}

# by rewriting one side into the other
def so_both(aa, bb, h1, h2):
  Equal.trans(Bool, Bool.and(aa, bb), Bool.and(True{}, bb), True{},
    Equal.cong(Bool, Bool, xx => Bool.and(xx, bb), aa, True{}, h1), h2)

# --- texts ---

# any text will do
def any(-A: Data, _value: A) -> Bool:  # noqa: L001 only proofs read it
  True{}

# whatever text a value is
law text_sound.of:
  for +txt: Maybe<&2, String>
  for +at: Check.At
  {Defs.sound(String, value => any(String, value), Check.text.of(txt, at))
    == True{} : Bool}

def text_sound.of(txt, at):
  match txt:
    case Some{_}:
      {==}
    case None{}:
      refuse_told(String, value => any(String, value), "string_type",
        "a valid string", at)

# a text
law text_sound:
  for +at: Check.At
  {Defs.sound(String, value => any(String, value), Check.text(at)) == True{}
    : Bool}

# from text_sound.of
def text_sound(at):
  text_sound.of(Json.as_str(Check.value.of(at)), at)

# whatever text a value is
law one_sound.on:
  for +names: List<&2, String>
  for +txt: Maybe<&2, String>
  for +at: Check.At
  {Defs.sound(String, value => List.contains(~String, ~String.eq, names, value),
    Check.one.on(names, txt, at)) == True{} : Bool}

def one_sound.on(names, txt, at):
  match txt:
    case None{}:
      none_told(value => List.contains(~String, ~String.eq, names, value),
        Check.listed(names), at)
    case Some{+txt}:
      unless_sound(String,
        value => List.contains(~String, ~String.eq, names, value),
        Bool.not(List.contains(~String, ~String.eq, names, txt)),
        _u => Check.none.of(Check.listed(names), at), Check.Good{txt},
        none_told(value => List.contains(~String, ~String.eq, names, value),
          Check.listed(names), at),
        ee => not_wrong(List.contains(~String, ~String.eq, names, txt), ee))

# one of the names
law one_sound:
  for +names: List<&2, String>
  for +at: Check.At
  {Defs.sound(String, value => List.contains(~String, ~String.eq, names, value),
    Check.one(names, at)) == True{} : Bool}

# from one_sound.on
def one_sound(names, at):
  one_sound.on(names, Json.as_str(Check.value.of(at)), at)

# --- whole numbers ---

# whether a text was a whole number
def is_count(count: N.Count) -> Bool:  # noqa: L001 only proofs read it
  match count:
    case N.Odd{}:
      False{}
    case N.Far{_}:
      True{}
    case N.Is{_}:
      True{}

# one that is none is told of
law told_sound:
  for +count: N.Count
  for -odd: Unit -> Check.Read<N.Count>
  for hh: {Defs.sound(N.Count, xx => is_count(xx), odd(Unit{})) == True{}
    : Bool}
  {Defs.sound(N.Count, xx => is_count(xx), Check.count.told(count, odd))
    == True{} : Bool}

# by the cases of count
def told_sound(count, odd, hh):
  match count:
    case N.Odd{}:
      hh
    case N.Far{_}:
      {==}
    case N.Is{_}:
      {==}

# whatever number or text a value is
law count_sound.on:
  for +num: Maybe<&2, String>
  for +txt: Maybe<&2, String>
  for +at: Check.At
  {Defs.sound(N.Count, xx => is_count(xx), Check.count.on(num, txt, at))
    == True{} : Bool}

def count_sound.on(num, txt, at):
  match num txt:
    case Some{+raw} _:
      told_sound(Check.count.num(N.count(raw), raw), _u => Check.fraction(at),
        refuse_told(N.Count, xx => is_count(xx), "int_from_float",
          "a valid integer, got a number with a fractional part", at))
    case None{} Some{+raw}:
      told_sound(N.count(String.trim(raw)), _u => Check.refuse(N.Count,
        "int_parsing",
        "a valid integer, unable to parse string as an integer", at),
        refuse_told(N.Count, xx => is_count(xx), "int_parsing",
          "a valid integer, unable to parse string as an integer", at))
    case None{} None{}:
      refuse_told(N.Count, xx => is_count(xx), "int_type", "a valid integer",
        at)

# a value as a whole number
law count_sound:
  for +at: Check.At
  {Defs.sound(N.Count, xx => is_count(xx), Check.count(at)) == True{} : Bool}

# from count_sound.on
def count_sound(at):
  count_sound.on(Json.as_num(Check.value.of(at)),
    Json.as_str(Check.value.of(at)), at)

# whether a number from 0 up is within its bounds
def in_bounds(+low: U32, high: Maybe<&2, U32>, +value: U32) -> Bool:  # noqa: L001 only proofs read it
  Bool.and(Bool.not(U32.is_lt(value, low)), Values.under(value, high))  # noqa: S012 as check.bend asks it

# a number that is not below its bound is within them, or told of
law under_sound:
  for +low: U32
  for +high: Maybe<&2, U32>
  for +value: U32
  for +at: Check.At
  for +ee: {U32.is_lt(value, low) == False{} : Bool}
  {Defs.sound(U32, xx => in_bounds(low, high, xx), Check.under(high, value, at))
    == True{} : Bool}

# by the cases of high
def under_sound(low, high, value, at, ee):
  match high:
    case None{}:
      so_both(Bool.not(U32.is_lt(value, low)), True{},
        so_not(U32.is_lt(value, low), ee), {==})
    case Some{+most}:
      unless_sound(U32, xx => in_bounds(low, Some{most}, xx),
        U32.is_gt(value, most), _u => Check.high(U32, N.digits(most), at),
        Check.Good{value},
        high_told(U32, xx => in_bounds(low, Some{most}, xx), N.digits(most),
          at),
        gt => so_both(Bool.not(U32.is_lt(value, low)),
          Bool.not(U32.is_gt(value, most)), so_not(U32.is_lt(value, low), ee),
          so_not(U32.is_gt(value, most), gt)))

# any number is
law whole_sound.of:
  for +low: U32
  for +high: Maybe<&2, U32>
  for +count: N.Count
  for +at: Check.At
  for +hh: {is_count(count) == True{} : Bool}
  {Defs.sound(U32, xx => in_bounds(low, high, xx),
    Check.whole.of(low, high, count, at)) == True{} : Bool}

def whole_sound.of(low, high, count, at, hh):
  match count:
    case N.Odd{}:
      hh
    case N.Far{True{}}:
      low_told(U32, xx => in_bounds(low, high, xx), N.digits(low), at)
    case N.Far{False{}}:
      high_told(U32, xx => in_bounds(low, high, xx),
        N.digits(Maybe.default(&2, U32, high, 4294967295)), at)
    case N.Is{N.Minus{_}}:
      low_told(U32, xx => in_bounds(low, high, xx), N.digits(low), at)
    case N.Is{N.Plus{+value}}:
      unless_sound(U32, xx => in_bounds(low, high, xx), U32.is_lt(value, low),
        _u => Check.low(U32, N.digits(low), at), Check.under(high, value, at),
        low_told(U32, xx => in_bounds(low, high, xx), N.digits(low), at),
        lt => under_sound(low, high, value, at, lt))

# a whole number from 0 up
law whole_sound:
  for +low: U32
  for +high: Maybe<&2, U32>
  for +at: Check.At
  {Defs.sound(U32, xx => in_bounds(low, high, xx), Check.whole(low, high, at))
    == True{} : Bool}

# from Sound.then_sound, count_sound and whole_sound.of
def whole_sound(low, high, at):
  Sound.then_sound(N.Count, U32, xx => is_count(xx),
    xx => in_bounds(low, high, xx), Check.count(at),
    count => Check.whole.of(low, high, count, at), count_sound(at),
    count => hh => whole_sound.of(low, high, count, at, hh))

# whether a whole number is within its bounds
def within(  # noqa: L001 only proofs read it
  low: Maybe<&2, N.Int>,
  high: Maybe<&2, N.Int>,
  +value: N.Int
) -> Bool:
  Bool.and(Values.int.over(value, low), Values.int.under(value, high))

# one that is not below its bound is within them, or told of
law under_int_sound:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  for +value: N.Int
  for +at: Check.At
  for +ee: {Values.int.over(value, low) == True{} : Bool}
  {Defs.sound(N.Int, xx => within(low, high, xx),
    Check.under.int(high, value, at)) == True{} : Bool}

# by the cases of high
def under_int_sound(low, high, value, at, ee):
  match high:
    case None{}:
      so_both(Values.int.over(value, low), True{}, ee, {==})
    case Some{+most}:
      unless_sound(N.Int, xx => within(low, Some{most}, xx),
        N.less(most, value), _u => Check.high(N.Int, N.show(most), at),
        Check.Good{value},
        high_told(N.Int, xx => within(low, Some{most}, xx), N.show(most), at),
        gt => so_both(Values.int.over(value, low),
          Bool.not(N.less(most, value)), ee, so_not(N.less(most, value), gt)))

# any whole number is
law within_int_sound:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  for +value: N.Int
  for +at: Check.At
  {Defs.sound(N.Int, xx => within(low, high, xx),
    Check.within.int(low, high, value, at)) == True{} : Bool}

# by the cases of low
def within_int_sound(low, high, value, at):
  match low:
    case None{}:
      under_int_sound(None{}, high, value, at, {==})
    case Some{+least}:
      unless_sound(N.Int, xx => within(Some{least}, high, xx),
        N.less(value, least), _u => Check.low(N.Int, N.show(least), at),
        Check.under.int(high, value, at),
        low_told(N.Int, xx => within(Some{least}, high, xx), N.show(least), at),
        lt => under_int_sound(Some{least}, high, value, at,
          so_not(N.less(value, least), lt)))

# whatever a value is as a whole number
law signed_sound.of:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  for +count: N.Count
  for +at: Check.At
  for +hh: {is_count(count) == True{} : Bool}
  {Defs.sound(N.Int, xx => within(low, high, xx),
    Check.signed.of(low, high, count, at)) == True{} : Bool}

def signed_sound.of(low, high, count, at, hh):
  match count:
    case N.Odd{}:
      hh
    case N.Far{True{}}:
      low_told(N.Int, xx => within(low, high, xx),
        N.show(Maybe.default(&2, N.Int, low, N.Minus{4294967295})), at)
    case N.Far{False{}}:
      high_told(N.Int, xx => within(low, high, xx),
        N.show(Maybe.default(&2, N.Int, high, N.Plus{4294967295})), at)
    case N.Is{+value}:
      within_int_sound(low, high, value, at)

# a whole number, below 0 too
law signed_sound:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  for +at: Check.At
  {Defs.sound(N.Int, xx => within(low, high, xx), Check.signed(low, high, at))
    == True{} : Bool}

# from Sound.then_sound, count_sound and signed_sound.of
def signed_sound(low, high, at):
  Sound.then_sound(N.Count, N.Int, xx => is_count(xx),
    xx => within(low, high, xx), Check.count(at),
    count => Check.signed.of(low, high, count, at), count_sound(at),
    count => hh => signed_sound.of(low, high, count, at, hh))

# --- other single values ---

# whether a number's digits are a JSON number
def is_number(value: S.Decimal) -> Bool:  # noqa: L001 only proofs read it
  match value:
    case S.Decimal{digits}:
      Value.num.ok(digits)

# a number's text is kept when it is one
law number_sound:
  for +raw: String
  for +txt: Maybe<&2, String>
  for +at: Check.At
  for +ok: Bool
  for +ee: {Value.num.ok(raw) == ok : Bool}
  {Defs.sound(S.Decimal, xx => is_number(xx),
    Check.decimal.on(Json.as_num(Value.num.go(raw, ok)), txt, at)) == True{}
    : Bool}

# by the cases of txt and ok, with refuse_told
def number_sound(raw, txt, at, ok, ee):
  match txt ok:
    case _ True{}:
      ee
    case None{} False{}:
      refuse_told(S.Decimal, xx => is_number(xx), "float_type",
        "a valid number", at)
    case Some{_} False{}:
      refuse_told(S.Decimal, xx => is_number(xx), "float_parsing",
        "a valid number, unable to parse string as a number", at)

# whatever number or text a value is
law decimal_sound.on:
  for +num: Maybe<&2, String>
  for +txt: Maybe<&2, String>
  for +at: Check.At
  {Defs.sound(S.Decimal, xx => is_number(xx),
    Check.decimal.on(Check.number.at(num, txt), txt, at)) == True{} : Bool}

def decimal_sound.on(num, txt, at):
  match num txt:
    case Some{+raw} txt:
      number_sound(raw, txt, at, Value.num.ok(raw), {==})
    case None{} Some{+raw}:
      number_sound(String.trim(raw), Some{raw}, at,
        Value.num.ok(String.trim(raw)), {==})
    case None{} None{}:
      refuse_told(S.Decimal, xx => is_number(xx), "float_type",
        "a valid number", at)

# a number by its digits
law decimal_sound:
  for +at: Check.At
  {Defs.sound(S.Decimal, xx => is_number(xx), Check.decimal(at)) == True{}
    : Bool}

# from decimal_sound.on
def decimal_sound(at):
  decimal_sound.on(Json.as_num(Check.value.of(at)),
    Json.as_str(Check.value.of(at)), at)

# a flag's text
law flag_sound.of:
  for +yes: Bool
  for +no: Bool
  for +at: Check.At
  {Defs.sound(Bool, xx => any(Bool, xx), Check.flag.of(yes, no, at)) == True{}
    : Bool}

def flag_sound.of(yes, no, at):
  match yes no:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      refuse_told(Bool, xx => any(Bool, xx), "bool_parsing",
        "a valid boolean, unable to interpret input", at)

# whatever flag or text a value is
law flag_sound.on:
  for +given: Maybe<&2, Bool>
  for +txt: Maybe<&2, String>
  for +at: Check.At
  {Defs.sound(Bool, xx => any(Bool, xx), Check.flag.on(given, txt, at))
    == True{} : Bool}

def flag_sound.on(given, txt, at):
  match given txt:
    case Some{_} _:
      {==}
    case None{} Some{+raw}:
      +low = String.to_lower(raw)
      flag_sound.of(List.contains(~String, ~String.eq, ["true", "1"], low),
        List.contains(~String, ~String.eq, ["false", "0"], low), at)
    case None{} None{}:
      refuse_told(Bool, xx => any(Bool, xx), "bool_type", "a valid boolean", at)

# a flag
law flag_sound:
  for +at: Check.At
  {Defs.sound(Bool, xx => any(Bool, xx), Check.flag(at)) == True{} : Bool}

# from flag_sound.on
def flag_sound(at):
  flag_sound.on(Json.as_bool(Check.value.of(at)),
    Json.as_str(Check.value.of(at)), at)

# an object
law object_sound:
  for +at: Check.At
  {Defs.sound(Value.Json, xx => Json.is_obj(xx), Check.object(at)) == True{}
    : Bool}

# from unless_sound, refuse_told and not_wrong
def object_sound(at):
  +value = Check.value.of(at)
  unless_sound(Value.Json, xx => Json.is_obj(xx), Bool.not(Json.is_obj(value)),
    _u => Check.refuse(Value.Json, "dict_type", "a valid dictionary", at),
    Check.Good{value},
    refuse_told(Value.Json, xx => Json.is_obj(xx), "dict_type",
      "a valid dictionary", at),
    ee => not_wrong(Json.is_obj(value), ee))

# of a text that is too short or too long
def length_told(
  -ok: String -> Bool,
  -kind: String,
  -says: String,
  -key: String,
  -bound: U32,
  -txt: String,
  at: Check.At
) -> {Defs.sound(String, ok, Check.length(kind, says, key, bound, txt, at)) == True{} : Bool}:
  match at:
    case Check.At{_, _}:
      {==}

# that two that don't hold are both not
def both_not(
  one: Bool,
  two: Bool,
  first: {one == False{} : Bool},
  second: {two == False{} : Bool}
) -> {Bool.and(Bool.not(one), Bool.not(two)) == True{} : Bool}:
  %Equal.sym(Bool, one, False{}, first) : {Bool.and(Bool.not(_), Bool.not(two)) == True{} : Bool}
  %Equal.sym(Bool, two, False{}, second) : {Bool.not(_) == True{} : Bool}
  {==}

# a text that was taken is of its form
def formed_sound.text(
  form: Form.Form,
  +txt: String,
  +at: Check.At
) -> {Defs.sound(String, value => Form.holds(form, value), Check.formed.text(form, txt, at)) == True{} : Bool}:
  match form:
    case Form.Length{+low, +high}:
      unless_sound(String, value => Form.holds(Form.Length{low, high}, value), Form.short(txt, low),
        _u => Check.length("string_too_short", "least", "min_length", low, txt, at),
        Check.unless(String, Form.long(txt, high),
          _u => Check.length("string_too_long", "most", "max_length", high, txt, at), Check.Good{txt}),
        length_told(value => Form.holds(Form.Length{low, high}, value), "string_too_short", "least", "min_length",
          low, txt, at),
        short => unless_sound(String, value => Form.holds(Form.Length{low, high}, value), Form.long(txt, high),
          _u => Check.length("string_too_long", "most", "max_length", high, txt, at), Check.Good{txt},
          length_told(value => Form.holds(Form.Length{low, high}, value), "string_too_long", "most", "max_length",
            high, txt, at),
          long => both_not(Form.short(txt, low), Form.long(txt, high), short, long)))
    case Form.DateTime{}:
      unless_sound(String, value => Form.holds(Form.DateTime{}, value), Bool.not(Form.date_time(txt)),
        _u => Check.refuse(String, "datetime_parsing", "a valid datetime, in RFC 3339 form", at), Check.Good{txt},
        refuse_told(String, value => Form.holds(Form.DateTime{}, value), "datetime_parsing",
          "a valid datetime, in RFC 3339 form", at),
        ee => not_wrong(Form.date_time(txt), ee))

def formed_sound.on(
  form: Form.Form,
  txt: Maybe<&2, String>,
  +at: Check.At
) -> {Defs.sound(String, value => Form.holds(form, value), Check.formed.on(form, txt, at)) == True{} : Bool}:
  match txt:
    case None{}:
      refuse_told(String, value => Form.holds(form, value), "string_type", "a valid string", at)
    case Some{txt}:
      formed_sound.text(form, txt, at)

# a text of a form
def formed_sound(
  form: Form.Form,
  +at: Check.At
) -> {Defs.sound(String, value => Form.holds(form, value), Check.formed(form, at)) == True{} : Bool}:
  formed_sound.on(form, Json.as_str(Check.value.of(at)), at)
