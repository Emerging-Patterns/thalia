# proofs of laws/LongNumbersAreWhole.bend
import Base
import ezjson@1.15.0.0/main.bend as Json
import ../src/number.bend as N
import ../src/check.bend as Check
import ../src/long.bend as Long
import ../laws/LongNumbersAreWhole.bend as Laws

# by the digits being all 0
def Laws.zero_is_zero(int, frac, down, exp, below, zero):
  %Equal.sym(Bool, Long.zeros(int ++ frac), True{}, zero) :
    {Long.judged(_, Long.broken(down, exp, String.length(frac),
      Long.leading(String.reverse(int ++ frac))), below)
      == N.Is{N.Plus{0}} : N.Count}
  {==}

# no count of places is less than none
law none_behind:
  for places: Nat
  {Nat.is_gt(0n, places) == False{} : Bool}

# by the cases of places
def none_behind(places):
  match places:
    case 0n:
      {==}
    case 1n+_:
      {==}

# so nothing is behind the point
law unbroken:
  for exp: N.Size
  for +spare: Nat
  {Long.broken(False{}, exp, 0n, spare) == False{} : Bool}

# by the cases of the exponent
def unbroken(exp, spare):
  match exp:
    case N.Size{places}:
      none_behind(Nat.add(spare, U32.to_nat(places)))
    case N.Past{}:
      {==}
    case N.Unread{}:
      none_behind(spare)

# by unbroken
def Laws.no_fraction_whole(int, exp, below, other):
  %Equal.sym(Bool, Long.zeros(int ++ ""), False{}, other) :
    {Long.judged(_, Long.broken(False{}, exp, String.length(""),
      Long.leading(String.reverse(int ++ ""))), below)
      == N.Far{below} : N.Count}
  %Equal.sym(Bool, Long.broken(False{}, exp, 0n,
    Long.leading(String.reverse(int ++ ""))), False{},
    unbroken(exp, Long.leading(String.reverse(int ++ "")))) :
    {Long.judged(False{}, _, below) == N.Far{below} : N.Count}
  {==}

# by the digits not being all 0
def Laws.far_up_whole(int, frac, below, other):
  %Equal.sym(Bool, Long.zeros(int ++ frac), False{}, other) :
    {Long.judged(_, False{}, below) == N.Far{below} : N.Count}
  {==}

# by the digits not being all 0
def Laws.far_down_broken(int, frac, below, other):
  %Equal.sym(Bool, Long.zeros(int ++ frac), False{}, other) :
    {Long.judged(_, True{}, below) == N.Odd{} : N.Count}
  {==}

# by rewriting what was read
def Laws.long_judged(raw, own, js):
  %Equal.sym(N.Count, N.count(raw), N.Odd{}, own) :
    {Check.count.num(_, raw) == Long.read(raw) : N.Count}
  %Equal.sym(N.Count, N.count(Maybe.default(&2, String, Json.num.js(raw), "")),
    N.Odd{}, js) : {Check.count.js(_, raw) == Long.read(raw) : N.Count}
  {==}
