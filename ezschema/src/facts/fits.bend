# Which numbers a U32 holds: all below one that it holds.
import Base
import ./nat.bend as Nat

# the word a number is, n bits of it
def word(+nn: Nat, value: Nat) -> Word(nn):  # noqa: L001 only proofs read it
  match value:
    case 0n:
      Word.zero(nn)
    case 1n+pp:
      Word.inc(nn, word(nn, pp))

# twice a number is that with a 0 bit
law word_double:
  for +nn: Nat
  for +value: Nat
  {word(1n+nn, Nat.double(value)) == WCon{False{}, word(nn, value)}
    : Word(1n+nn)}

# by induction on value
def word_double(nn, value):
  match value:
    case 0n:
      {==}
    case 1n+(+pp):
      Equal.cong(Word(1n+nn), Word(1n+nn),
        ww => Word.inc(1n+nn, Word.inc(1n+nn, ww)),
        word(1n+nn, Nat.double(pp)), WCon{False{}, word(nn, pp)},
        word_double(nn, pp))

# the word of a word's value is that word
law word_back:
  for +nn: Nat
  for +ww: Word(nn)
  {word(nn, Word.to_nat(nn, ww)) == ww : Word(nn)}

# by induction on nn and ww
def word_back(nn, ww):
  match nn ww:
    case 0n WNil{}:
      {==}
    case 1n+(+pp) WCon{False{}, +tail}:
      Equal.trans(Word(1n+pp), word(1n+pp, Nat.double(Word.to_nat(pp, tail))),
        WCon{False{}, word(pp, Word.to_nat(pp, tail))}, WCon{False{}, tail},
        word_double(pp, Word.to_nat(pp, tail)),
        Equal.cong(Word(pp), Word(1n+pp), tt => WCon{False{}, tt},
          word(pp, Word.to_nat(pp, tail)), tail, word_back(pp, tail)))
    case 1n+(+pp) WCon{True{}, +tail}:
      Equal.trans(Word(1n+pp),
        Word.inc(1n+pp, word(1n+pp, Nat.double(Word.to_nat(pp, tail)))),
        WCon{True{}, word(pp, Word.to_nat(pp, tail))}, WCon{True{}, tail},
        Equal.cong(Word(1n+pp), Word(1n+pp), xx => Word.inc(1n+pp, xx),
          word(1n+pp, Nat.double(Word.to_nat(pp, tail))),
          WCon{False{}, word(pp, Word.to_nat(pp, tail))},
          word_double(pp, Word.to_nat(pp, tail))),
        Equal.cong(Word(pp), Word(1n+pp), tt => WCon{True{}, tt},
          word(pp, Word.to_nat(pp, tail)), tail, word_back(pp, tail)))

# what follows for a word that ends in a 1, by what the rest of the word has
law inc_down.even:
  for +pp: Nat
  for +tail: Word(pp)
  for +half: Nat
  for +value: Nat
  for ih: @+less: Nat
    -> @+he: {Word.to_nat(pp, Word.inc(pp, tail)) == 1n+less : Nat}
    -> {Word.to_nat(pp, tail) == less : Nat}
  for +hh: {Word.to_nat(pp, Word.inc(pp, tail)) == half : Nat}
  for +ht: {Nat.double(half) == 1n+value : Nat}
  {1n+Nat.double(Word.to_nat(pp, tail)) == value : Nat}

def inc_down.even(pp, tail, half, value, ih, hh, ht):
  match half:
    case 0n:
      Empty.absurd({1n+Nat.double(Word.to_nat(pp, tail)) == value : Nat},
        Nat.absurd_zero(value, ht))
    case 1n+(+hp):
      %Nat.pred(1n+Nat.double(hp), value, ht) :
        {1n+Nat.double(Word.to_nat(pp, tail)) == _ : Nat}
      Equal.cong(Nat, Nat, xx => 1n+Nat.double(xx), Word.to_nat(pp, tail), hp,
        ih(hp, hh))

# a word that has something after one more had one less before
law inc_down:
  for +nn: Nat
  for +ww: Word(nn)
  for +value: Nat
  for +h: {Word.to_nat(nn, Word.inc(nn, ww)) == 1n+value : Nat}
  {Word.to_nat(nn, ww) == value : Nat}

# by induction on nn and ww
def inc_down(nn, ww, value, h):
  match nn ww:
    case 0n WNil{}:
      Empty.absurd({0n == value : Nat}, Nat.absurd_zero(value, h))
    case 1n+(+pp) WCon{False{}, +tail}:
      Nat.pred(Nat.double(Word.to_nat(pp, tail)), value, h)
    case 1n+(+pp) WCon{True{}, +tail}:
      inc_down.even(pp, tail, Word.to_nat(pp, Word.inc(pp, tail)), value,
        less => he => inc_down(pp, tail, less, he), {==}, h)

# whether a number is what the U32 made of it holds
def holds(value: Nat) -> Data:  # noqa: L001 only proofs read it
  {U32.to_nat(U32.from_nat(value)) == value : Nat}

# Base makes the same word
law from_nat_word:
  for +value: Nat
  {U32.from_nat(value) == U32{word(32n, value)} : U32}

# by induction on value
def from_nat_word(value):
  match value:
    case 0n:
      {==}
    case 1n+(+pp):
      Equal.cong(U32, U32, xx => U32.inc(xx), U32.from_nat(pp),
        U32{word(32n, pp)}, from_nat_word(pp))

# a U32 of a U32's value is that U32
law from_to:
  for +value: U32
  {U32.from_nat(U32.to_nat(value)) == value : U32}

# by the cases of value, with from_nat_word and word_back
def from_to(value):
  match value:
    case U32{+ww}:
      Equal.trans(U32, U32.from_nat(Word.to_nat(32n, ww)),
        U32{word(32n, Word.to_nat(32n, ww))}, U32{ww},
        from_nat_word(Word.to_nat(32n, ww)),
        Equal.cong(Word(32n), U32, xx => U32{xx},
          word(32n, Word.to_nat(32n, ww)), ww, word_back(32n, ww)))

# a U32 holds its own value
law holds_own:
  for +value: U32
  holds(U32.to_nat(value))

# from from_to
def holds_own(value):
  Equal.cong(U32, Nat, xx => U32.to_nat(xx),
    U32.from_nat(U32.to_nat(value)), value, from_to(value))

# as inc_down, of a U32
law inc_down_u32:
  for +value: U32
  for +less: Nat
  for +hh: {U32.to_nat(U32.inc(value)) == 1n+less : Nat}
  {U32.to_nat(value) == less : Nat}

# by the cases of value, with inc_down
def inc_down_u32(value, less, hh):
  match value:
    case U32{+ww}:
      inc_down(32n, ww, less, hh)

# and it holds what is less
law holds_less:
  for +more: Nat
  for +value: Nat
  for +hh: holds(Nat.add(more, value))
  holds(value)

# by induction on more
def holds_less(more, value, hh):
  match more:
    case 0n:
      hh
    case 1n+(+pp):
      holds_less(pp, value, inc_down_u32(U32.from_nat(Nat.add(pp, value)),
        Nat.add(pp, value), hh))
