# A whole number's text is a JSON number.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../number.bend as N
import ./bools.bend as Bools
import ./nat.bend as Nat
import ./digits.bend as Digits

# where a number's first digit is read: at its start, or after a minus
def start(below: Bool) -> Value.Num:  # noqa: L001 only proofs read it
  match below:
    case False{}:
      Value.NStart{}
    case True{}:
      Value.NInt{}

# a digit after the first
law after_digit:
  for +ones: Nat
  for +small: {Nat.is_lt(ones, 10n) == True{} : Bool}
  {Value.num.ok.step(Value.NDig{}, U32.from_nat(Nat.add(48n, ones)))
    == Value.NDig{} : Value.Num}

# by the cases of ones, with Bools.impossible
def after_digit(ones, small):
  match ones:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      Empty.absurd({Value.num.ok.step(Value.NDig{}, U32.from_nat(58n))
        == Value.NDig{} : Value.Num}, Bools.impossible(small))
    case 11n+more:
      Empty.absurd({Value.num.ok.step(Value.NDig{},
        U32.from_nat(Nat.add(59n, more))) == Value.NDig{} : Value.Num},
        Bools.impossible(small))

# a first digit that is no 0
law first_digit:
  for +below: Bool
  for +ones: Nat
  for +small: {Nat.is_lt(1n+ones, 10n) == True{} : Bool}
  {Value.num.ok.step(start(below), U32.from_nat(Nat.add(49n, ones)))
    == Value.NDig{} : Value.Num}

# by the cases of below and ones, with Bools.impossible
def first_digit(below, ones, small):
  match below ones:
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n:
      {==}
    case False{} 7n:
      {==}
    case False{} 8n:
      {==}
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n:
      {==}
    case True{} 7n:
      {==}
    case True{} 8n:
      {==}
    case below 9n:
      Empty.absurd({Value.num.ok.step(start(below), U32.from_nat(58n))
        == Value.NDig{} : Value.Num}, Bools.impossible(small))
    case below 10n+more:
      Empty.absurd({Value.num.ok.step(start(below),
        U32.from_nat(Nat.add(59n, more))) == Value.NDig{} : Value.Num},
        Bools.impossible(small))

# the digits of a quotient and a remainder of ten, when those of a smaller
# number are ones (`ih`)
law show_ok.fin:
  for +below: Bool
  for +fuel: Nat
  for +acc: String
  for parts: Nat & Nat
  for ih: @+less: Nat -> @+rest: String
    -> @+enough: {Digits.at_most(1n+less, fuel) == True{} : Bool}
    -> {Value.num.ok.go(Nat.show.go(fuel, 1n+less, rest), start(below))
      == Value.num.ok.go(rest, Value.NDig{}) : Bool}
  for +small: {Nat.is_digit(parts) == True{} : Bool}
  for +enough: {Digits.at_most(Nat.whole(parts), 1n+fuel) == True{} : Bool}
  for +some: {Nat.is_eq(Nat.whole(parts), 0n) == False{} : Bool}
  {Value.num.ok.go(Nat.show.fin(fuel, acc, Nat.show.put(parts)), start(below))
    == Value.num.ok.go(acc, Value.NDig{}) : Bool}

def show_ok.fin(below, fuel, acc, parts, ih, small, enough, some):
  match parts:
    case (0n, 0n):
      Empty.absurd({Value.num.ok.go(SCon{Chr{U32.from_nat(48n)}, acc},
        start(below)) == Value.num.ok.go(acc, Value.NDig{}) : Bool},
        Bools.absurd(some))
    case (0n, 1n+(+ones)):
      Equal.cong(Value.Num, Bool, st => Value.num.ok.go(acc, st),
        Value.num.ok.step(start(below), U32.from_nat(Nat.add(49n, ones))),
        Value.NDig{}, first_digit(below, ones, small))
    case (1n+(+pp), +ones):
      Equal.trans(Bool,
        Value.num.ok.go(Nat.show.go(fuel, 1n+pp,
          SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, acc}), start(below)),
        Value.num.ok.go(SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, acc},
          Value.NDig{}),
        Value.num.ok.go(acc, Value.NDig{}),
        ih(pp, SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, acc},
          Digits.tens_left(pp, ones, fuel, enough)),
        Equal.cong(Value.Num, Bool, st => Value.num.ok.go(acc, st),
          Value.num.ok.step(Value.NDig{}, U32.from_nat(Nat.add(48n, ones))),
          Value.NDig{}, after_digit(ones, small)))

# as `fin`, of the parts a number has
law show_ok.at:
  for +below: Bool
  for +fuel: Nat
  for +less: Nat
  for +acc: String
  for ih: @+less: Nat -> @+rest: String
    -> @+enough: {Digits.at_most(1n+less, fuel) == True{} : Bool}
    -> {Value.num.ok.go(Nat.show.go(fuel, 1n+less, rest), start(below))
      == Value.num.ok.go(rest, Value.NDig{}) : Bool}
  for +enough: {Digits.at_most(1n+less, 1n+fuel) == True{} : Bool}
  {Value.num.ok.go(Nat.show.fin(fuel, acc,
    Nat.show.put(Nat.divmod(1n+less, 10n))), start(below))
    == Value.num.ok.go(acc, Value.NDig{}) : Bool}

def show_ok.at(below, fuel, less, acc, ih, enough):
  show_ok.fin(below, fuel, acc, Nat.divmod(1n+less, 10n), ih,
    Nat.divmod_digit(1n+less, 9n, 0n, 0n, {==}),
    Equal.trans(Bool,
      Digits.at_most(Nat.whole(Nat.divmod(1n+less, 10n)), 1n+fuel),
      Digits.at_most(1n+less, 1n+fuel), True{},
      Equal.cong(Nat, Bool, xx => Digits.at_most(xx, 1n+fuel),
        Nat.whole(Nat.divmod(1n+less, 10n)), 1n+less, Nat.by_ten(1n+less)),
      enough),
    Equal.cong(Nat, Bool, xx => Nat.is_eq(xx, 0n),
      Nat.whole(Nat.divmod(1n+less, 10n)), 1n+less, Nat.by_ten(1n+less)))

# after the digits of a number that is no 0, a JSON number is among digits
law show_ok:
  for +below: Bool
  for +fuel: Nat
  for +less: Nat
  for +acc: String
  for +enough: {Digits.at_most(1n+less, fuel) == True{} : Bool}
  {Value.num.ok.go(Nat.show.go(fuel, 1n+less, acc), start(below))
    == Value.num.ok.go(acc, Value.NDig{}) : Bool}

# by induction on fuel
def show_ok(below, fuel, less, acc, enough):
  match fuel:
    case 0n:
      Empty.absurd({Value.num.ok.go(acc, start(below))
        == Value.num.ok.go(acc, Value.NDig{}) : Bool}, Bools.impossible(enough))
    case 1n+(+fp):
      show_ok.at(below, fp, less, acc,
        ll => rr => ee => show_ok(below, fp, ll, rr, ee), enough)

# a number's digits are a JSON number
law nat_ok:
  for +below: Bool
  for +nn: Nat
  {Value.num.ok.go(Nat.show(nn), start(below)) == True{} : Bool}

# by the cases of below and nn
def nat_ok(below, nn):
  match below nn:
    case True{} 0n:
      {==}
    case False{} 0n:
      {==}
    case below 1n+(+less):
      show_ok.at(below, 1n+less, less, SNil{},
        ll => rr => ee => show_ok(below, 1n+less, ll, rr, ee),
        Digits.at_most_next(1n+less, 1n+less, Digits.at_most_same(1n+less)))

# the text of a number that is one is that number
law as_written:
  for +raw: String
  for +ok: {Value.num.ok(raw) == True{} : Bool}
  {Json.num(raw) == Value.JNum{raw} : Value.Json}

# by rewriting one side into the other
def as_written(raw, ok):
  Equal.cong(Bool, Value.Json, xx => Value.num.go(raw, xx), Value.num.ok(raw),
    True{}, ok)

# a whole number's text is a JSON number
law int_ok:
  for +value: N.Int
  {Value.num.ok(N.show(value)) == True{} : Bool}

# by the cases of value, with nat_ok
def int_ok(value):
  match value:
    case N.Plus{+size}:
      nat_ok(False{}, U32.to_nat(size))
    case N.Minus{+size}:
      nat_ok(True{}, U32.to_nat(size))
