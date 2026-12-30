# An RFC 3339 `date-time` by its parts, how one is written and which parts make
# one that exists (section 5.6 of the RFC, and its Gregorian calendar).
import Base

# a date and a time to the second, a character each, with what stands between
# them: `y1 y2 y3 y4 a m1 m2 b d1 d2 t h1 h2 c i1 i2 e s1 s2`
type Stamp is Data:
  Stamp{y1: Char, y2: Char, y3: Char, y4: Char, a: Char, m1: Char, m2: Char, b: Char, d1: Char, d2: Char, t: Char,
    h1: Char, h2: Char, c: Char, i1: Char, i2: Char, e: Char, s1: Char, s2: Char}

# a fraction of a second: none, or a dot and one digit or more
type Fraction is Data:
  NoFraction{}
  Fraction{dot: Char, first: Char, more: String}

# the offset from UTC: a letter, or a sign, hours and minutes
type Offset is Data:
  Utc{z: Char}
  Offset{sign: Char, h1: Char, h2: Char, colon: Char, m1: Char, m2: Char}

# the offset's text
def offset(zone: Offset) -> String:
  match zone:
    case Utc{z}:
      SCon{z, SNil{}}
    case Offset{sign, h1, h2, colon, m1, m2}:
      SCon{sign, SCon{h1, SCon{h2, SCon{colon, SCon{m1, SCon{m2, SNil{}}}}}}}

# the fraction and the offset
def after(fraction: Fraction, zone: Offset) -> String:
  match fraction:
    case NoFraction{}:
      offset(zone)
    case Fraction{dot, first, more}:
      SCon{dot, SCon{first, String.append(more, offset(zone))}}

# the whole text
def written(stamp: Stamp, fraction: Fraction, zone: Offset) -> String:
  match stamp:
    case Stamp{y1, y2, y3, y4, a, m1, m2, b, d1, d2, t, h1, h2, c, i1, i2, e, s1, s2}:
      SCon{y1, SCon{y2, SCon{y3, SCon{y4, SCon{a, SCon{m1, SCon{m2, SCon{b, SCon{d1, SCon{d2,
        SCon{t, SCon{h1, SCon{h2, SCon{c, SCon{i1, SCon{i2, SCon{e, SCon{s1, SCon{s2,
        after(fraction, zone)}}}}}}}}}}}}}}}}}}}

# --- which parts exist ---

# the code of a character
def code(char: Char) -> U32:
  match char:
    case Chr{code}:
      code

# whether a character is `0` to `9`
def is_digit(+char: Char) -> Bool:
  U32.is_lt(U32.sub(code(char), 48), 10)

# whether all of a text is digits
def digits(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{char, rest}:
      Bool.and(is_digit(char), digits(rest))

# the number two digits say
def number(tens: Char, ones: Char) -> U32:
  U32.add(U32.mul(U32.sub(code(tens), 48), 10), U32.sub(code(ones), 48))

# whether a number is from `low` to `high`
def from_to(+number: U32, low: U32, high: U32) -> Bool:
  Bool.and(U32.is_le(low, number), U32.is_le(number, high))

# February has 29 days in a year that 4 divides, but for one that 100 divides
# and 400 doesn't
def leap(+year: U32) -> Bool:
  Bool.or(Bool.and(U32.is_eq(U32.mod(year, 4), 0), Bool.not(U32.is_eq(U32.mod(year, 100), 0))),
    U32.is_eq(U32.mod(year, 400), 0))

# the days of a month: April, June, September and November have 30
def days(year: U32, +month: U32) -> U32:
  Bool.pick(U32, U32.is_eq(month, 2), Bool.pick(U32, leap(year), 29, 28),
    Bool.pick(U32, Bool.or(Bool.or(U32.is_eq(month, 4), U32.is_eq(month, 6)),
      Bool.or(U32.is_eq(month, 9), U32.is_eq(month, 11))), 30, 31))

# whether these are a date that exists
def date(
  +y1: Char,
  +y2: Char,
  +y3: Char,
  +y4: Char,
  +m1: Char,
  +m2: Char,
  +d1: Char,
  +d2: Char
) -> Bool:
  Bool.and(Bool.and(Bool.and(Bool.and(is_digit(y1), is_digit(y2)), Bool.and(is_digit(y3), is_digit(y4))),
    Bool.and(Bool.and(is_digit(m1), is_digit(m2)), Bool.and(is_digit(d1), is_digit(d2)))),
    Bool.and(from_to(number(m1, m2), 1, 12),
      from_to(number(d1, d2), 1, days(U32.add(U32.mul(number(y1, y2), 100), number(y3, y4)), number(m1, m2)))))

# whether these are an hour of the day and a minute of an hour
def clock(+h1: Char, +h2: Char, +m1: Char, +m2: Char) -> Bool:
  Bool.and(Bool.and(Bool.and(is_digit(h1), is_digit(h2)), Bool.and(is_digit(m1), is_digit(m2))),
    Bool.and(U32.is_le(number(h1, h2), 23), U32.is_le(number(m1, m2), 59)))

# whether these are a second of a minute: a leap second is not taken
def second(+s1: Char, +s2: Char) -> Bool:
  Bool.and(Bool.and(is_digit(s1), is_digit(s2)), U32.is_le(number(s1, s2), 59))

# `-` `-` `:` `:` and `T` or `t`, then a date, a time and a second that exist
def stamped(stamp: Stamp) -> Bool:
  match stamp:
    case Stamp{+y1, +y2, +y3, +y4, +a, +m1, +m2, +b, +d1, +d2, +t, +h1, +h2, +c, +i1, +i2, +e, +s1, +s2}:
      Bool.and(Bool.and(Bool.and(Bool.and(U32.is_eq(code(a), 45), U32.is_eq(code(b), 45)),
          Bool.and(U32.is_eq(code(c), 58), U32.is_eq(code(e), 58))),
        Bool.or(U32.is_eq(code(t), 84), U32.is_eq(code(t), 116))),
        Bool.and(Bool.and(date(y1, y2, y3, y4, m1, m2, d1, d2), clock(h1, h2, i1, i2)), second(s1, s2)))

# none, or `.` and digits
def parted(fraction: Fraction) -> Bool:
  match fraction:
    case NoFraction{}:
      True{}
    case Fraction{dot, first, more}:
      Bool.and(U32.is_eq(code(dot), 46), Bool.and(is_digit(first), digits(more)))

# `Z` or `z`, or `+` or `-`, an hour, `:` and a minute
def offsetted(zone: Offset) -> Bool:
  match zone:
    case Utc{+z}:
      Bool.or(U32.is_eq(code(z), 90), U32.is_eq(code(z), 122))
    case Offset{+sign, h1, h2, colon, m1, m2}:
      Bool.and(Bool.and(Bool.or(U32.is_eq(code(sign), 43), U32.is_eq(code(sign), 45)), U32.is_eq(code(colon), 58)),
        clock(h1, h2, m1, m2))

# that a text is written from parts that exist
def Written(text: String) -> Type:
  &stamp: Stamp -> &fraction: Fraction -> &zone: Offset ->
    {text == written(stamp, fraction, zone) : String} & {stamped(stamp) == True{} : Bool} &
    {parted(fraction) == True{} : Bool} & {offsetted(zone) == True{} : Bool}
