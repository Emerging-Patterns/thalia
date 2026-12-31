# What else a text has to be than a text: of a length, or a date-time. A length
# is counted in characters (code points), as JSON Schema counts it. A date-time
# is RFC 3339's `date-time` (laws/DateTimesAreRfc3339.bend).
import Base

# a text of `low` to `high` characters, or a date-time
type Form is Data:
  Length{low: U32, high: U32}
  DateTime{}

# --- lengths ---

# whether a text has fewer characters than `low`
def short(text: String, low: U32) -> Bool:
  Nat.is_lt(String.length(text), U32.to_nat(low))

# whether a text has more characters than `high`
def long(text: String, high: U32) -> Bool:
  Nat.is_gt(String.length(text), U32.to_nat(high))

# --- date-times ---

# whether a character is a digit
def digit(char: Char) -> Bool:
  match char:
    case Chr{code}:
      U32.is_lt(U32.sub(code, 48), 10)

# whether a character is the one of this code
def coded(char: Char, code: U32) -> Bool:
  match char:
    case Chr{found}:
      U32.is_eq(found, code)

# the number two digits say
def two(tens: Char, ones: Char) -> U32:
  match tens ones:
    case Chr{tens} Chr{ones}:
      U32.add(U32.mul(U32.sub(tens, 48), 10), U32.sub(ones, 48))

# whether a number is from `low` to `high`
def in_range(+number: U32, low: U32, high: U32) -> Bool:
  Bool.and(U32.is_le(low, number), U32.is_le(number, high))

# whether a year of the Gregorian calendar has a 29 February
def leap(+year: U32) -> Bool:
  Bool.or(Bool.and(U32.is_eq(U32.mod(year, 4), 0), U32.is_ne(U32.mod(year, 100), 0)),
    U32.is_eq(U32.mod(year, 400), 0))

# the days of a month of a year
def days(year: U32, +month: U32) -> U32:
  Bool.pick(U32, U32.is_eq(month, 2), Bool.pick(U32, leap(year), 29, 28),
    Bool.pick(U32, Bool.or(Bool.or(U32.is_eq(month, 4), U32.is_eq(month, 6)),
      Bool.or(U32.is_eq(month, 9), U32.is_eq(month, 11))), 30, 31))

# `full-date`: four digits, a month and a day that the month has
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
  Bool.and(Bool.and(Bool.and(Bool.and(digit(y1), digit(y2)), Bool.and(digit(y3), digit(y4))),
    Bool.and(Bool.and(digit(m1), digit(m2)), Bool.and(digit(d1), digit(d2)))),
    Bool.and(in_range(two(m1, m2), 1, 12),
      in_range(two(d1, d2), 1, days(U32.add(U32.mul(two(y1, y2), 100), two(y3, y4)), two(m1, m2)))))

# an hour and a minute, of a time or of an offset
def clock(+h1: Char, +h2: Char, +m1: Char, +m2: Char) -> Bool:
  Bool.and(Bool.and(Bool.and(digit(h1), digit(h2)), Bool.and(digit(m1), digit(m2))),
    Bool.and(U32.is_le(two(h1, h2), 23), U32.is_le(two(m1, m2), 59)))

# the second; 60, a leap second, is refused
def second(+s1: Char, +s2: Char) -> Bool:
  Bool.and(Bool.and(digit(s1), digit(s2)), U32.is_le(two(s1, s2), 59))

# `time-offset`, and nothing after it: `Z`, or a sign, hours and minutes
def zone(text: String) -> Bool:
  match text:
    case SCon{+z, SNil{}}:
      Bool.or(coded(z, 90), coded(z, 122))
    case SCon{+sign, SCon{h1, SCon{h2, SCon{colon, SCon{m1, SCon{m2, SNil{}}}}}}}:
      Bool.and(Bool.and(Bool.or(coded(sign, 43), coded(sign, 45)), coded(colon, 58)), clock(h1, h2, m1, m2))
    case _:
      False{}

# what is after a character: it and the rest, unless it is a digit
def undigited.on(digit: Bool, here: String, after: Unit -> String) -> String:
  match digit:
    case True{}:
      after(Unit{})
    case False{}:
      here

# what is after the digits a text starts with
def undigited(text: String) -> String:
  match text:
    case SNil{}:
      SNil{}
    case SCon{+char, +rest}:
      undigited.on(digit(char), SCon{char, rest}, _u => undigited(rest))

# after the `.` of a fraction of a second: a digit or more, and the offset
def fraction(text: String) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{char, rest}:
      Bool.and(digit(char), zone(undigited(rest)))

# after the first character that follows the seconds, by whether it is a `.`
def ending.on(point: Bool, char: Char, rest: String) -> Bool:
  match point:
    case True{}:
      fraction(rest)
    case False{}:
      zone(SCon{char, rest})

# after the seconds: a fraction or none, and the offset
def ending(text: String) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{+char, rest}:
      ending.on(coded(char, 46), char, rest)

# `date-time`: a date, `T`, a time and its offset
def date_time(text: String) -> Bool:
  match text:
    case SCon{+y1, SCon{+y2, SCon{+y3, SCon{+y4, SCon{+a, SCon{+m1, SCon{+m2, SCon{+b, SCon{+d1, SCon{+d2,
        SCon{+t, SCon{+h1, SCon{+h2, SCon{+c, SCon{+i1, SCon{+i2, SCon{+e, SCon{+s1, SCon{+s2,
        rest}}}}}}}}}}}}}}}}}}}:
      Bool.and(Bool.and(Bool.and(Bool.and(coded(a, 45), coded(b, 45)), Bool.and(coded(c, 58), coded(e, 58))),
        Bool.or(coded(t, 84), coded(t, 116))),
        Bool.and(Bool.and(date(y1, y2, y3, y4, m1, m2, d1, d2), clock(h1, h2, i1, i2)),
          Bool.and(second(s1, s2), ending(rest))))
    case _:
      False{}

# --- either ---

# whether a text is of a form
def holds(form: Form, +text: String) -> Bool:
  match form:
    case Length{low, high}:
      Bool.and(Bool.not(short(text, low)), Bool.not(long(text, high)))
    case DateTime{}:
      date_time(text)
