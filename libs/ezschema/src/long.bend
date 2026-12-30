# Whether a JSON number that JavaScript doesn't write as plain digits is a
# whole one: 1e21 is, 1e-7 isn't.
#
# Trusted, not proved: that ezjson's `num.js` writes every whole number under
# 1e21 as its digits (its own laws), so that one that gets here and is whole is
# 0 or past a U32; and that a number's text is shorter than 4294967295.
import Base
import ezjson@1.10.0.0/src/fixed.bend as Fixed
import ./number.bend as N

# whether every digit is a 0
def zeros(txt: String) -> Bool:
  match txt:
    case SNil{}:
      True{}
    case SCon{ch, more}:
      Bool.and(Char.is_eq(ch, '0'), zeros(more))

# one more 0, when this is one
def leading.at(zero: Bool, more: Unit -> Nat) -> Nat:
  match zero:
    case True{}:
      1n+more(Unit{})
    case False{}:
      0n

# how many 0s a text starts with
def leading(txt: String) -> Nat:
  match txt:
    case SNil{}:
      0n
    case SCon{ch, more}:
      leading.at(Char.is_eq(ch, '0'), _u => leading(more))

# whether a digit that isn't 0 is left behind the point, moved by the exponent:
# `after` digits are behind it as written, and `spare` 0s end the digits
def broken(down: Bool, exp: N.Size, after: Nat, spare: Nat) -> Bool:
  match down exp:
    case False{} N.Size{places}:
      Nat.is_gt(after, Nat.add(spare, U32.to_nat(places)))
    case True{} N.Size{places}:
      Nat.is_gt(Nat.add(after, U32.to_nat(places)), spare)
    case False{} N.Past{}:
      False{}
    case True{} N.Past{}:
      True{}
    case _ N.Unread{}:
      Nat.is_gt(after, spare)

# what the number is: 0, one with a fraction, or one too far from 0
def judged(zero: Bool, fraction: Bool, below: Bool) -> N.Count:
  match zero fraction:
    case True{} _:
      N.Is{N.Plus{0}}
    case False{} True{}:
      N.Odd{}
    case False{} False{}:
      N.Far{below}

# the number with these digits before and behind the point and this exponent,
# below 0 or not
def parted(
  int: String,
  +frac: String,
  down: Bool,
  exp: N.Size,
  below: Bool
) -> N.Count:
  +digits = int ++ frac
  judged(zeros(digits), broken(down, exp, String.length(frac),
    leading(String.reverse(digits))), below)

# the number of a text that was cut into its parts
def cut(
  parts: (String & String) & (Bool & String),
  below: Bool
) -> N.Count:
  ((int, frac), (down, exp)) = parts
  parted(int, frac, down, N.number(exp, N.Unread{}), below)

# a sign, then the unsigned rest
def signed(below: Bool, ch: Char, rest: String) -> N.Count:
  match below:
    case True{}:
      cut(Fixed.parts(rest), True{})
    case False{}:
      cut(Fixed.parts(SCon{ch, rest}), False{})

# what a JSON number's text is as a whole number
def read(txt: String) -> N.Count:
  match txt:
    case SNil{}:
      N.Odd{}
    case SCon{+ch, rest}:
      signed(Char.is_eq(ch, '-'), ch, rest)
