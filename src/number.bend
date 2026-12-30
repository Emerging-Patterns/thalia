# Whole numbers and their digits.
import Base

# a whole number, at most 4294967295 from 0; `minus` makes one below it
type Int is Data:
  Plus{size: U32}
  Minus{size: U32}

# the whole number this far below 0
def minus(+size: U32) -> Int:
  Bool.pick(Int, U32.is_zero(size), Plus{0}, Minus{size})

# whether the first is less than the second
def less(one: Int, two: Int) -> Bool:
  match one two:
    case Plus{one} Plus{two}:
      U32.is_lt(one, two)
    case Minus{one} Minus{two}:
      U32.is_lt(two, one)
    case Minus{_} Plus{_}:
      True{}
    case Plus{_} Minus{_}:
      False{}

# --- writing ---

# a number's decimal digits
def digits(size: U32) -> String:
  Nat.show(U32.to_nat(size))

# a whole number as text
def show(value: Int) -> String:
  match value:
    case Plus{size}:
      digits(size)
    case Minus{size}:
      SCon{'-', digits(size)}

# --- reading ---

# the number some digits say: there are none or something else is among them,
# it is more than a U32 holds, or it is this
type Size is Data:
  Unread{}
  Past{}
  Size{value: U32}

# a number as a U32 when that holds it: `value` is what it holds of it
def fit.on(+number: Nat, +value: U32) -> Size:
  Bool.pick(Size, Nat.is_eq(U32.to_nat(value), number), Size{value}, Past{})

# a number as a U32
def fit(+number: Nat) -> Size:
  fit.on(number, U32.from_nat(number))

# a number with one more digit after it
def more(size: Size, digit: Nat) -> Size:
  match size:
    case Unread{}:
      fit(digit)
    case Past{}:
      Past{}
    case Size{value}:
      fit(Nat.add(Nat.mul(U32.to_nat(value), 10n), digit))

# the value of a digit
def digit(char: Char) -> Maybe<&2, Nat>:
  match char:
    case Chr{+code}:
      Bool.pick(Maybe<&2, Nat>, U32.is_lt(U32.sub(code, 48), 10),
        Some{U32.to_nat(U32.sub(code, 48))}, None{})

# the number a text says after the digits read so far
def number.on(digit: Maybe<&2, Nat>, size: Size, rest: Size -> Size) -> Size:
  match digit:
    case None{}:
      Unread{}
    case Some{digit}:
      rest(more(size, digit))

# the number a text says after the digits read so far
def number(txt: String, size: Size) -> Size:
  match txt:
    case SNil{}:
      size
    case SCon{char, txt}:
      number.on(digit(char), size, size => number(txt, size))

# what a text is as a whole number: none, one too far from 0, or this
type Count is Data:
  Odd{}
  Far{below: Bool}
  Is{value: Int}

# a number below 0, or not
def count.of(size: Size, below: Bool) -> Count:
  match size below:
    case Unread{} _:
      Odd{}
    case Past{} below:
      Far{below}
    case Size{value} False{}:
      Is{Plus{value}}
    case Size{+value} True{}:
      Is{minus(value)}

# digits, or a minus and digits
def count.on(size: Size, txt: String) -> Count:
  match size txt:
    case Unread{} SCon{'-', txt}:
      count.of(number(txt, Unread{}), True{})
    case size _:
      count.of(size, False{})

# what a text is as a whole number
def count(+txt: String) -> Count:
  count.on(number(txt, Unread{}), txt)
