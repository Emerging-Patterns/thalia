# Sums, and what a division by ten leaves.
import Base
import ./bools.bend as Bools

# a number after one more is not none
law absurd_zero:
  for -aa: Nat
  for +h: {0n == 1n+aa : Nat}
  Empty

# from Bools.absurd
def absurd_zero(aa, h):
  Bools.absurd(Equal.cong(Nat, Bool, nn => Nat.is_eq(nn, 0n), 0n, 1n+aa, h))

# the number before
def before(nn: Nat) -> Nat:  # noqa: L001 only proofs read it
  match nn:
    case 0n:
      0n
    case 1n+pp:
      pp

# numbers are the same when those after them are
law pred:
  for -aa: Nat
  for -bb: Nat
  for +h: {1n+aa == 1n+bb : Nat}
  {aa == bb : Nat}

# by rewriting one side into the other
def pred(aa, bb, h):
  Equal.cong(Nat, Nat, nn => before(nn), 1n+aa, 1n+bb, h)

# nothing more
law add_zero:
  for +aa: Nat
  {Nat.add(aa, 0n) == aa : Nat}

# by induction on aa
def add_zero(aa):
  match aa:
    case 0n:
      {==}
    case 1n+pp:
      Equal.cong(Nat, Nat, nn => 1n+nn, Nat.add(pp, 0n), pp, add_zero(pp))

# one more on the right
law add_succ:
  for +aa: Nat
  for +bb: Nat
  {Nat.add(aa, 1n+bb) == 1n+Nat.add(aa, bb) : Nat}

# by induction on aa
def add_succ(aa, bb):
  match aa:
    case 0n:
      {==}
    case 1n+pp:
      Equal.cong(Nat, Nat, nn => 1n+nn, Nat.add(pp, 1n+bb), 1n+Nat.add(pp, bb),
        add_succ(pp, bb))

# sums in any order
law add_comm:
  for +aa: Nat
  for +bb: Nat
  {Nat.add(aa, bb) == Nat.add(bb, aa) : Nat}

# by induction on aa
def add_comm(aa, bb):
  match aa:
    case 0n:
      Equal.sym(Nat, Nat.add(bb, 0n), bb, add_zero(bb))
    case 1n+(+pp):
      Equal.trans(Nat, 1n+Nat.add(pp, bb), 1n+Nat.add(bb, pp),
        Nat.add(bb, 1n+pp), Equal.cong(Nat, Nat, nn => 1n+nn,
          Nat.add(pp, bb), Nat.add(bb, pp), add_comm(pp, bb)),
        Equal.sym(Nat, Nat.add(bb, 1n+pp), 1n+Nat.add(bb, pp),
          add_succ(bb, pp)))

# a number is less than one more than it with something
law less_more:
  for +aa: Nat
  for +bb: Nat
  {Nat.is_lt(aa, 1n+Nat.add(aa, bb)) == True{} : Bool}

# by induction on aa
def less_more(aa, bb):
  match aa:
    case 0n:
      {==}
    case 1n+pp:
      less_more(pp, bb)

# --- by ten ---

# a quotient and a remainder of ten, as the number they are of
def whole(parts: Nat & Nat) -> Nat:  # noqa: L001 only proofs read it
  (tens, ones) = parts
  Nat.add(Nat.mul(tens, 10n), ones)

# whether a remainder is a digit
def is_digit(parts: Nat & Nat) -> Bool:  # noqa: L001 only proofs read it
  (_tens, ones) = parts
  Nat.is_lt(ones, 10n)

# ten more than the tens so far, and none of the rest: `left` is what the rest
# lacked of nine
law ten_more:
  for +np: Nat
  for +tens: Nat
  for +ones: Nat
  for +h: {Nat.add(ones, 0n) == 9n : Nat}
  {Nat.add(np, Nat.add(Nat.mul(1n+tens, 10n), 0n))
    == 1n+Nat.add(np, Nat.add(Nat.mul(tens, 10n), ones)) : Nat}

# from add_zero, add_comm and add_succ
def ten_more(np, tens, ones, h):
  +tt = {Nat.mul(tens, 10n) : Nat}
  +nine = Equal.trans(Nat, 9n, Nat.add(ones, 0n), ones,
    Equal.sym(Nat, Nat.add(ones, 0n), 9n, h), add_zero(ones))
  %nine : {Nat.add(np, Nat.add(Nat.mul(1n+tens, 10n), 0n))
    == 1n+Nat.add(np, Nat.add(tt, _)) : Nat}
  %Equal.sym(Nat, Nat.add(tt, 9n), Nat.add(9n, tt), add_comm(tt, 9n)) :
    {Nat.add(np, Nat.add(Nat.mul(1n+tens, 10n), 0n))
      == 1n+Nat.add(np, _) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.mul(1n+tens, 10n), 0n), Nat.mul(1n+tens, 10n),
    add_zero(Nat.mul(1n+tens, 10n))) :
    {Nat.add(np, _) == 1n+Nat.add(np, Nat.add(9n, tt)) : Nat}
  add_succ(np, Nat.add(9n, tt))

# one more of the rest
law one_more:
  for +np: Nat
  for +tens: Nat
  for +ones: Nat
  {Nat.add(np, Nat.add(tens, 1n+ones)) == 1n+Nat.add(np, Nat.add(tens, ones)) : Nat}

# from add_succ
def one_more(np, tens, ones):
  %Equal.sym(Nat, Nat.add(tens, 1n+ones), 1n+Nat.add(tens, ones),
    add_succ(tens, ones)) :
    {Nat.add(np, _) == 1n+Nat.add(np, Nat.add(tens, ones)) : Nat}
  add_succ(np, Nat.add(tens, ones))

# Base counts down from nine: what is counted and what is left make nine
law divmod_whole:
  for +nn: Nat
  for +left: Nat
  for +tens: Nat
  for +ones: Nat
  for +h: {Nat.add(ones, left) == 9n : Nat}
  {whole(Nat.divmod.go(nn, left, tens, ones))
    == Nat.add(nn, Nat.add(Nat.mul(tens, 10n), ones)) : Nat}

# by induction on nn
def divmod_whole(nn, left, tens, ones, h):
  match nn:
    case 0n:
      {==}
    case 1n+(+np):
      match left:
        case 0n:
          Equal.trans(Nat, whole(Nat.divmod.go(np, ones, 1n+tens, 0n)),
            Nat.add(np, Nat.add(Nat.mul(1n+tens, 10n), 0n)),
            1n+Nat.add(np, Nat.add(Nat.mul(tens, 10n), ones)),
            divmod_whole(np, ones, 1n+tens, 0n, Equal.trans(Nat, ones,
              Nat.add(ones, 0n), 9n, Equal.sym(Nat, Nat.add(ones, 0n), ones,
                add_zero(ones)), h)),
            ten_more(np, tens, ones, h))
        case 1n+(+lp):
          Equal.trans(Nat, whole(Nat.divmod.go(np, lp, tens, 1n+ones)),
            Nat.add(np, Nat.add(Nat.mul(tens, 10n), 1n+ones)),
            1n+Nat.add(np, Nat.add(Nat.mul(tens, 10n), ones)),
            divmod_whole(np, lp, tens, 1n+ones, Equal.trans(Nat,
              1n+Nat.add(ones, lp), Nat.add(ones, 1n+lp), 9n,
              Equal.sym(Nat, Nat.add(ones, 1n+lp), 1n+Nat.add(ones, lp),
                add_succ(ones, lp)), h)),
            one_more(np, Nat.mul(tens, 10n), ones))

# and what is counted is a digit
law divmod_digit:
  for +nn: Nat
  for +left: Nat
  for +tens: Nat
  for +ones: Nat
  for +h: {Nat.add(ones, left) == 9n : Nat}
  {is_digit(Nat.divmod.go(nn, left, tens, ones)) == True{} : Bool}

# by induction on nn
def divmod_digit(nn, left, tens, ones, h):
  match nn:
    case 0n:
      %h : {Nat.is_lt(ones, 1n+_) == True{} : Bool}
      less_more(ones, left)
    case 1n+(+np):
      match left:
        case 0n:
          divmod_digit(np, ones, 1n+tens, 0n, Equal.trans(Nat, ones,
            Nat.add(ones, 0n), 9n, Equal.sym(Nat, Nat.add(ones, 0n), ones,
              add_zero(ones)), h))
        case 1n+(+lp):
          divmod_digit(np, lp, tens, 1n+ones, Equal.trans(Nat,
            1n+Nat.add(ones, lp), Nat.add(ones, 1n+lp), 9n,
            Equal.sym(Nat, Nat.add(ones, 1n+lp), 1n+Nat.add(ones, lp),
              add_succ(ones, lp)), h))

# ten of a number and a digit are that number again
law by_ten:
  for +nn: Nat
  {whole(Nat.divmod(nn, 10n)) == nn : Nat}

# from divmod_whole and add_zero
def by_ten(nn):
  Equal.trans(Nat, whole(Nat.divmod.go(nn, 9n, 0n, 0n)), Nat.add(nn, 0n), nn,
    divmod_whole(nn, 9n, 0n, 0n, {==}), add_zero(nn))
