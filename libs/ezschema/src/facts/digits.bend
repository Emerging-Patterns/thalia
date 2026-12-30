# The digits of a number read as that number.
import Base
import ../number.bend as N
import ./bools.bend as Bools
import ./nat.bend as Nat
import ./fits.bend as Fits

# whether the first is at most the second
def at_most(one: Nat, two: Nat) -> Bool:  # noqa: L001 only proofs read it
  match one two:
    case 0n _:
      True{}
    case 1n+_ 0n:
      False{}
    case 1n+one 1n+two:
      at_most(one, two)

# at most itself
law at_most_same:
  for +aa: Nat
  {at_most(aa, aa) == True{} : Bool}

# by induction on aa
def at_most_same(aa):
  match aa:
    case 0n:
      {==}
    case 1n+pp:
      at_most_same(pp)

# and at most one more
law at_most_next:
  for +aa: Nat
  for +bb: Nat
  for +hh: {at_most(aa, bb) == True{} : Bool}
  {at_most(aa, 1n+bb) == True{} : Bool}

# by induction on aa and bb
def at_most_next(aa, bb, hh):
  match aa bb:
    case 0n _:
      {==}
    case 1n+pp 0n:
      Empty.absurd({at_most(1n+pp, 1n) == True{} : Bool},
        Bools.impossible(hh))
    case 1n+(+pp) 1n+(+qq):
      at_most_next(pp, qq, hh)

# and at most that with anything
law at_most_more:
  for +more: Nat
  for +aa: Nat
  for +bb: Nat
  for +hh: {at_most(aa, bb) == True{} : Bool}
  {at_most(aa, Nat.add(more, bb)) == True{} : Bool}

# by induction on more
def at_most_more(more, aa, bb, hh):
  match more:
    case 0n:
      hh
    case 1n+(+pp):
      at_most_next(aa, Nat.add(pp, bb), at_most_more(pp, aa, bb, hh))

# one after the other
law at_most_then:
  for +aa: Nat
  for +bb: Nat
  for +cc: Nat
  for +ab: {at_most(aa, bb) == True{} : Bool}
  for +bc: {at_most(bb, cc) == True{} : Bool}
  {at_most(aa, cc) == True{} : Bool}

# by induction on aa, bb and cc
def at_most_then(aa, bb, cc, ab, bc):
  match aa bb cc:
    case 0n _ _:
      {==}
    case 1n+pp 0n cc:
      Empty.absurd({at_most(1n+pp, cc) == True{} : Bool},
        Bools.impossible(ab))
    case 1n+pp 1n+qq 0n:
      Empty.absurd({at_most(1n+pp, 0n) == True{} : Bool},
        Bools.impossible(bc))
    case 1n+(+pp) 1n+(+qq) 1n+(+rr):
      at_most_then(pp, qq, rr, ab, bc)

# a number is at most ten of it
law at_most_tens:
  for +aa: Nat
  for +ones: Nat
  {at_most(aa, Nat.add(Nat.mul(aa, 10n), ones)) == True{} : Bool}

# by induction on aa
def at_most_tens(aa, ones):
  match aa:
    case 0n:
      {==}
    case 1n+(+pp):
      at_most_more(9n, pp, Nat.add(Nat.mul(pp, 10n), ones),
        at_most_tens(pp, ones))

# ten of a number, one more than which is left, leave that number
law tens_left:
  for +pp: Nat
  for +ones: Nat
  for +left: Nat
  for +hh: {at_most(Nat.add(Nat.mul(1n+pp, 10n), ones), 1n+left) == True{}
    : Bool}
  {at_most(1n+pp, left) == True{} : Bool}

# from at_most_then, at_most_more and at_most_tens
def tens_left(pp, ones, left, hh):
  at_most_then(1n+pp, 9n+Nat.add(Nat.mul(pp, 10n), ones), left,
    at_most_more(8n, pp, Nat.add(Nat.mul(pp, 10n), ones),
      at_most_tens(pp, ones)), hh)

# --- a digit ---

# a number is itself
law same_number:
  for +nn: Nat
  {Nat.is_eq(nn, nn) == True{} : Bool}

# by induction on nn
def same_number(nn):
  match nn:
    case 0n:
      {==}
    case 1n+pp:
      same_number(pp)

# a digit's character is that digit
law digit_back:
  for +ones: Nat
  for +hh: {Nat.is_lt(ones, 10n) == True{} : Bool}
  {N.digit(Chr{U32.from_nat(Nat.add(48n, ones))}) == Some{ones}
    : Maybe<&2, Nat>}

# by the cases of ones, with Bools.impossible
def digit_back(ones, hh):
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
      Empty.absurd({N.digit(Chr{U32.from_nat(58n)}) == Some{10n}
        : Maybe<&2, Nat>}, Bools.impossible(hh))
    case 11n+more:
      Empty.absurd({N.digit(Chr{U32.from_nat(Nat.add(59n, more))})
        == Some{11n+more} : Maybe<&2, Nat>},
        Bools.impossible(hh))

# a number a U32 holds is read as it
law fit_holds:
  for +nn: Nat
  for +hh: Fits.holds(nn)
  {N.fit(nn) == N.Size{U32.from_nat(nn)} : N.Size}

# from same_number
def fit_holds(nn, hh):
  %Equal.sym(Bool, Nat.is_eq(U32.to_nat(U32.from_nat(nn)), nn), True{},
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(U32.from_nat(nn)), nn),
      Nat.is_eq(nn, nn), True{},
      Equal.cong(Nat, Bool, xx => Nat.is_eq(xx, nn),
        U32.to_nat(U32.from_nat(nn)), nn, hh), same_number(nn))) :
    {Bool.pick(N.Size, _, N.Size{U32.from_nat(nn)}, N.Past{})
      == N.Size{U32.from_nat(nn)} : N.Size}
  {==}

# --- all digits ---

# what is read after a digit that the division left, for no more tens: the
# digit is the first
law read_first:
  for +ones: Nat
  for +acc: String
  for +small: {Nat.is_lt(ones, 10n) == True{} : Bool}
  for +hh: Fits.holds(ones)
  {N.number(SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, acc}, N.Unread{})
    == N.number(acc, N.Size{U32.from_nat(ones)}) : N.Size}

# from digit_back and fit_holds
def read_first(ones, acc, small, hh):
  %Equal.sym(Maybe<&2, Nat>, N.digit(Chr{U32.from_nat(Nat.add(48n, ones))}),
    Some{ones}, digit_back(ones, small)) :
    {N.number.on(_, N.Unread{}, size => N.number(acc, size))
      == N.number(acc, N.Size{U32.from_nat(ones)}) : N.Size}
  Equal.cong(N.Size, N.Size, size => N.number(acc, size), N.fit(ones),
    N.Size{U32.from_nat(ones)}, fit_holds(ones, hh))

# and after the tens, which were read before it
law read_next:
  for +tens: Nat
  for +ones: Nat
  for +acc: String
  for +small: {Nat.is_lt(ones, 10n) == True{} : Bool}
  for +ht: Fits.holds(tens)
  for +hh: Fits.holds(Nat.add(Nat.mul(tens, 10n), ones))
  {N.number(SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, acc},
    N.Size{U32.from_nat(tens)})
    == N.number(acc, N.Size{U32.from_nat(Nat.add(Nat.mul(tens, 10n), ones))})
    : N.Size}

# from digit_back and fit_holds
def read_next(tens, ones, acc, small, ht, hh):
  %Equal.sym(Maybe<&2, Nat>, N.digit(Chr{U32.from_nat(Nat.add(48n, ones))}),
    Some{ones}, digit_back(ones, small)) :
    {N.number.on(_, N.Size{U32.from_nat(tens)}, size => N.number(acc, size))
      == N.number(acc, N.Size{U32.from_nat(Nat.add(Nat.mul(tens, 10n), ones))})
      : N.Size}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(tens)), tens, ht) :
    {N.number(acc, N.fit(Nat.add(Nat.mul(_, 10n), ones)))
      == N.number(acc, N.Size{U32.from_nat(Nat.add(Nat.mul(tens, 10n), ones))})
      : N.Size}
  Equal.cong(N.Size, N.Size, size => N.number(acc, size),
    N.fit(Nat.add(Nat.mul(tens, 10n), ones)),
    N.Size{U32.from_nat(Nat.add(Nat.mul(tens, 10n), ones))},
    fit_holds(Nat.add(Nat.mul(tens, 10n), ones), hh))

# ten of a number are nine of it and the number
law nine_and_one:
  for +tens: Nat
  for +ones: Nat
  {Nat.add(Nat.add(Nat.mul(tens, 9n), ones), tens)
    == Nat.add(Nat.mul(tens, 10n), ones) : Nat}

# by induction on tens
def nine_and_one(tens, ones):
  match tens:
    case 0n:
      Nat.add_zero(ones)
    case 1n+(+pp):
      Equal.trans(Nat,
        9n+Nat.add(Nat.add(Nat.mul(pp, 9n), ones), 1n+pp),
        10n+Nat.add(Nat.add(Nat.mul(pp, 9n), ones), pp),
        10n+Nat.add(Nat.mul(pp, 10n), ones),
        Equal.cong(Nat, Nat, nn => 9n+nn,
          Nat.add(Nat.add(Nat.mul(pp, 9n), ones), 1n+pp),
          1n+Nat.add(Nat.add(Nat.mul(pp, 9n), ones), pp),
          Nat.add_succ(Nat.add(Nat.mul(pp, 9n), ones), pp)),
        Equal.cong(Nat, Nat, nn => 10n+nn,
          Nat.add(Nat.add(Nat.mul(pp, 9n), ones), pp),
          Nat.add(Nat.mul(pp, 10n), ones), nine_and_one(pp, ones)))

# what is held of a number is held of the same one
law holds_same:
  for +aa: Nat
  for +bb: Nat
  for +same: {aa == bb : Nat}
  for +hh: Fits.holds(aa)
  Fits.holds(bb)

# by rewriting one side into the other
def holds_same(aa, bb, same, hh):
  %same : Fits.holds(_)
  hh

# a U32 that holds a number holds its tens
law holds_tens:
  for +tens: Nat
  for +ones: Nat
  for +hh: Fits.holds(Nat.add(Nat.mul(tens, 10n), ones))
  Fits.holds(tens)

# from Fits.holds_less, holds_same and nine_and_one
def holds_tens(tens, ones, hh):
  Fits.holds_less(Nat.add(Nat.mul(tens, 9n), ones), tens,
    holds_same(Nat.add(Nat.mul(tens, 10n), ones),
      Nat.add(Nat.add(Nat.mul(tens, 9n), ones), tens),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(tens, 9n), ones), tens),
        Nat.add(Nat.mul(tens, 10n), ones), nine_and_one(tens, ones)), hh))

# the digits of a quotient and a remainder of ten, when those of a smaller
# number do (`ih`)
law show_read.fin:
  for +fuel: Nat
  for +acc: String
  for parts: Nat & Nat
  for ih: @+less: Nat -> @+rest: String
    -> @+enough: {at_most(1n+less, fuel) == True{} : Bool}
    -> @+holds: Fits.holds(1n+less)
    -> {N.number(Nat.show.go(fuel, 1n+less, rest), N.Unread{})
      == N.number(rest, N.Size{U32.from_nat(1n+less)}) : N.Size}
  for +small: {Nat.is_digit(parts) == True{} : Bool}
  for +enough: {at_most(Nat.whole(parts), 1n+fuel) == True{} : Bool}
  for +holds: Fits.holds(Nat.whole(parts))
  {N.number(Nat.show.fin(fuel, acc, Nat.show.put(parts)), N.Unread{})
    == N.number(acc, N.Size{U32.from_nat(Nat.whole(parts))}) : N.Size}

def show_read.fin(fuel, acc, parts, ih, small, enough, holds):
  match parts:
    case (0n, +ones):
      read_first(ones, acc, small, holds)
    case (1n+(+pp), +ones):
      Equal.trans(N.Size,
        N.number(Nat.show.go(fuel, 1n+pp,
          SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, acc}), N.Unread{}),
        N.number(SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, acc},
          N.Size{U32.from_nat(1n+pp)}),
        N.number(acc,
          N.Size{U32.from_nat(Nat.add(Nat.mul(1n+pp, 10n), ones))}),
        ih(pp, SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, acc},
          tens_left(pp, ones, fuel, enough), holds_tens(1n+pp, ones, holds)),
        read_next(1n+pp, ones, acc, small, holds_tens(1n+pp, ones, holds),
          holds))

# as `fin`, of the parts a number has
law show_read.at:
  for +fuel: Nat
  for +nn: Nat
  for +acc: String
  for ih: @+less: Nat -> @+rest: String
    -> @+enough: {at_most(1n+less, fuel) == True{} : Bool}
    -> @+holds: Fits.holds(1n+less)
    -> {N.number(Nat.show.go(fuel, 1n+less, rest), N.Unread{})
      == N.number(rest, N.Size{U32.from_nat(1n+less)}) : N.Size}
  for +enough: {at_most(nn, 1n+fuel) == True{} : Bool}
  for +holds: Fits.holds(nn)
  {N.number(Nat.show.fin(fuel, acc, Nat.show.put(Nat.divmod(nn, 10n))),
    N.Unread{}) == N.number(acc, N.Size{U32.from_nat(nn)}) : N.Size}

def show_read.at(fuel, nn, acc, ih, enough, holds):
  +back = Equal.sym(Nat, Nat.whole(Nat.divmod(nn, 10n)), nn, Nat.by_ten(nn))
  %Nat.by_ten(nn) : {N.number(Nat.show.fin(fuel, acc,
    Nat.show.put(Nat.divmod(nn, 10n))), N.Unread{})
    == N.number(acc, N.Size{U32.from_nat(_)}) : N.Size}
  show_read.fin(fuel, acc, Nat.divmod(nn, 10n), ih,
    Nat.divmod_digit(nn, 9n, 0n, 0n, {==}),
    Equal.trans(Bool, at_most(Nat.whole(Nat.divmod(nn, 10n)), 1n+fuel),
      at_most(nn, 1n+fuel), True{},
      Equal.cong(Nat, Bool, xx => at_most(xx, 1n+fuel),
        Nat.whole(Nat.divmod(nn, 10n)), nn, Nat.by_ten(nn)), enough),
    holds_same(nn, Nat.whole(Nat.divmod(nn, 10n)), back, holds))

# the digits before some text are read before it
law show_read:
  for +fuel: Nat
  for +less: Nat
  for +acc: String
  for +enough: {at_most(1n+less, fuel) == True{} : Bool}
  for +holds: Fits.holds(1n+less)
  {N.number(Nat.show.go(fuel, 1n+less, acc), N.Unread{})
    == N.number(acc, N.Size{U32.from_nat(1n+less)}) : N.Size}

# by induction on fuel
def show_read(fuel, less, acc, enough, holds):
  match fuel:
    case 0n:
      Empty.absurd({N.number(acc, N.Unread{})
        == N.number(acc, N.Size{U32.from_nat(1n+less)}) : N.Size},
        Bools.impossible(enough))
    case 1n+(+fp):
      show_read.at(fp, 1n+less, acc,
        ll => rr => ee => hh => show_read(fp, ll, rr, ee, hh), enough, holds)

# what a number's digits say is that number
law digits_back:
  for +nn: Nat
  for +holds: Fits.holds(nn)
  {N.number(Nat.show(nn), N.Unread{}) == N.Size{U32.from_nat(nn)} : N.Size}

# from the laws above, one after the other
def digits_back(nn, holds):
  show_read.at(nn, nn, SNil{},
    ll => rr => ee => hh => show_read(nn, ll, rr, ee, hh),
    at_most_next(nn, nn, at_most_same(nn)), holds)

# --- a whole number ---

# a U32's digits say that U32
law own_back:
  for +size: U32
  {N.number(N.digits(size), N.Unread{}) == N.Size{size} : N.Size}

# from digits_back, Fits.holds_own and Fits.from_to
def own_back(size):
  Equal.trans(N.Size, N.number(N.digits(size), N.Unread{}),
    N.Size{U32.from_nat(U32.to_nat(size))}, N.Size{size},
    digits_back(U32.to_nat(size), Fits.holds_own(size)),
    Equal.cong(U32, N.Size, xx => N.Size{xx},
      U32.from_nat(U32.to_nat(size)), size, Fits.from_to(size)))

# a number from 0 up is read as it was written
law plus_back:
  for +size: U32
  {N.count(N.digits(size)) == N.Is{N.Plus{size}} : N.Count}

# from own_back
def plus_back(size):
  Equal.cong(N.Size, N.Count, got => N.count.on(got, N.digits(size)),
    N.number(N.digits(size), N.Unread{}), N.Size{size}, own_back(size))

# a number below 0 is read as it was written
law minus_back:
  for +size: U32
  {N.count(N.show(N.Minus{size})) == N.Is{N.minus(size)} : N.Count}

# from own_back
def minus_back(size):
  Equal.cong(N.Size, N.Count, got => N.count.of(got, True{}),
    N.number(N.digits(size), N.Unread{}), N.Size{size}, own_back(size))
