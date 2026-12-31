# that looking through a body's words is looking through its octets
import Base
import 0xb8685a1199becb25163d4313eaae360a/src/facts/bools.bend as Bools

# equal bits, likewise
def bit(ab: Bool, bb: Bool, e: {Cmp.is_eq(Bool.cmp(ab, bb)) == True{} : Bool}) -> {ab == bb : Bool}:
  match ab bb:
    case False{} False{}:
      {==}
    case True{} True{}:
      {==}
    case False{} True{}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(e))
    case True{} False{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(e))

# a last step of a comparison that says equal
def fin(
  ab: Bool,
  bb: Bool,
  t: Cmp,
  e: {Cmp.is_eq(Word.cmp.fin(ab, bb, t)) == True{} : Bool}
) -> {t == EQ{} : Cmp} & {ab == bb : Bool}:
  match t:
    case LT{}:
      Empty.absurd({LT{} == EQ{} : Cmp} & {ab == bb : Bool}, Bools.impossible(e))
    case GT{}:
      Empty.absurd({GT{} == EQ{} : Cmp} & {ab == bb : Bool}, Bools.impossible(e))
    case EQ{}:
      ({==}, bit(ab, bb, e))

# two words are one, by their first bits and the rest
def same.con(
  p: Nat,
  ab: Bool,
  bb: Bool,
  at: Word(p),
  bt: Word(p),
  found: {Word.cmp(p, at, bt) == EQ{} : Cmp} & {ab == bb : Bool},
  rest: {Cmp.is_eq(Word.cmp(p, at, bt)) == True{} : Bool} -> {at == bt : Word(p)}
) -> {WCon{ab, at} == WCon{bb, bt} : Word(1n+p)}:
  (tail, head) = found
  same_tail = rest(Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), Word.cmp(p, at, bt), EQ{}, tail))
  %head : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
  %same_tail : {WCon{ab, at} == WCon{ab, _} : Word(1n+p)}
  {==}

# words that compare equal are the same word
def same(n: Nat, a: Word(n), b: Word(n), e: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          same.con(p, ab, bb, at, bt, fin(ab, bb, Word.cmp(p, at, bt), e), h => same(p, at, bt, h))

# numbers that compare equal are the same number
def equal(a: U32, b: U32, e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, same(32n, x, y, e))
