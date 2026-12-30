# A text without spaces is what is left of it when it is trimmed, and a number's
# digits are such a text.
import Base
import ../../src/number.bend as N
import ../../src/facts/bools.bend as Bools
import ../../src/facts/nat.bend as Nats

# whether there is no space in a text
def solid(txt: String) -> Bool:
  match txt:
    case SNil{}:
      True{}
    case SCon{char, more}:
      Bool.and(Bool.not(Char.is_space(char)), solid(more))

# --- trimming ---

# nothing goes from its start
law start_kept:
  for +txt: String
  for +hh: {solid(txt) == True{} : Bool}
  {String.trim_start(txt) == txt : String}

def start_kept(txt, hh):
  match txt:
    case SNil{}:
      {==}
    case SCon{+char, +more}:
      Equal.cong(Bool, String, xx => String.trim_start.if(more, char, xx),
        Char.is_space(char), False{}, Bools.not_true(Char.is_space(char),
          Bools.left(Bool.not(Char.is_space(char)), solid(more), hh)))

# turned around before some text it has none either
law turned_solid:
  for +txt: String
  for +acc: String
  for +h1: {solid(txt) == True{} : Bool}
  for +h2: {solid(acc) == True{} : Bool}
  {solid(String.reverse.go(txt, acc)) == True{} : Bool}

def turned_solid(txt, acc, h1, h2):
  match txt:
    case SNil{}:
      h2
    case SCon{+char, +more}:
      +first = Bools.left(Bool.not(Char.is_space(char)), solid(more), h1)
      turned_solid(more, SCon{char, acc},
        Bools.right(Bool.not(Char.is_space(char)), solid(more), h1),
        Bools.both(Bool.not(Char.is_space(char)), solid(acc), first, h2))

# turned around twice it is as it was
law turned_back:
  for +txt: String
  for +acc: String
  {String.reverse.go(String.reverse.go(txt, acc), SNil{})
    == String.reverse.go(acc, txt) : String}

def turned_back(txt, acc):
  match txt:
    case SNil{}:
      {==}
    case SCon{+char, +more}:
      turned_back(more, SCon{char, acc})

# nothing goes from either end
law trim_kept:
  for +txt: String
  for +hh: {solid(txt) == True{} : Bool}
  {String.trim(txt) == txt : String}

def trim_kept(txt, hh):
  Equal.trans(String, String.trim(txt), String.trim_end(txt), txt,
    Equal.cong(String, String, xx => String.trim_end(xx),
      String.trim_start(txt), txt, start_kept(txt, hh)),
    Equal.trans(String, String.trim_end(txt),
      String.reverse(String.reverse(txt)), txt,
      Equal.cong(String, String, xx => String.reverse(xx),
        String.trim_start(String.reverse(txt)), String.reverse(txt),
        start_kept(String.reverse(txt), turned_solid(txt, SNil{}, hh, {==}))),
      turned_back(txt, SNil{})))

# --- digits ---

# a digit's character is no space
law digit_solid:
  for +ones: Nat
  for +hh: {Nat.is_lt(ones, 10n) == True{} : Bool}
  {Bool.not(Char.is_space(Chr{U32.from_nat(Nat.add(48n, ones))})) == True{}
    : Bool}

def digit_solid(ones, hh):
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
      {==}
    case 11n+more:
      Empty.absurd({Bool.not(Char.is_space(
        Chr{U32.from_nat(Nat.add(59n, more))})) == True{} : Bool},
        Bools.impossible(hh))

# the digits of a quotient and a remainder of ten
law show_solid.fin:
  for +fuel: Nat
  for +acc: String
  for parts: Nat & Nat
  for ih: @+more: Nat -> @+rest: String
    -> @+hh: {solid(rest) == True{} : Bool}
    -> {solid(Nat.show.go(fuel, more, rest)) == True{} : Bool}
  for +small: {Nats.is_digit(parts) == True{} : Bool}
  for +hh: {solid(acc) == True{} : Bool}
  {solid(Nat.show.fin(fuel, acc, Nat.show.put(parts))) == True{} : Bool}

def show_solid.fin(fuel, acc, parts, ih, small, hh):
  match parts:
    case (0n, +ones):
      Bools.both(
        Bool.not(Char.is_space(Chr{U32.from_nat(Nat.add(48n, ones))})),
        solid(acc), digit_solid(ones, small), hh)
    case (1n+(+pp), +ones):
      ih(1n+pp, SCon{Chr{U32.from_nat(Nat.add(48n, ones))}, acc},
        Bools.both(
          Bool.not(Char.is_space(Chr{U32.from_nat(Nat.add(48n, ones))})),
          solid(acc), digit_solid(ones, small), hh))

# the digits before some text
law show_solid:
  for +fuel: Nat
  for +nn: Nat
  for +acc: String
  for +hh: {solid(acc) == True{} : Bool}
  {solid(Nat.show.go(fuel, nn, acc)) == True{} : Bool}

def show_solid(fuel, nn, acc, hh):
  match fuel:
    case 0n:
      hh
    case 1n+(+fp):
      show_solid.fin(fp, acc, Nat.divmod(nn, 10n),
        mm => rr => ee => show_solid(fp, mm, rr, ee),
        Nats.divmod_digit(nn, 9n, 0n, 0n, {==}), hh)

# a whole number has no space in it
law number_solid:
  for +value: N.Int
  {solid(N.show(value)) == True{} : Bool}

def number_solid(value):
  match value:
    case N.Plus{+size}:
      +nn = U32.to_nat(size)
      show_solid.fin(nn, SNil{}, Nat.divmod(nn, 10n),
        mm => rr => ee => show_solid(nn, mm, rr, ee),
        Nats.divmod_digit(nn, 9n, 0n, 0n, {==}), {==})
    case N.Minus{+size}:
      +nn = U32.to_nat(size)
      show_solid.fin(nn, SNil{}, Nat.divmod(nn, 10n),
        mm => rr => ee => show_solid(nn, mm, rr, ee),
        Nats.divmod_digit(nn, 9n, 0n, 0n, {==}), {==})

# so that it is left as it is
law number_kept:
  for +value: N.Int
  {String.trim(N.show(value)) == N.show(value) : String}

def number_kept(value):
  trim_kept(N.show(value), number_solid(value))
