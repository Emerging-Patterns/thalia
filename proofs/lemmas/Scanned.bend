# that looking through a body's words a word at a time is looking through its
# octets one at a time
import Base
import ezjson@1.14.0.0/src/octets.bend as Octets
import ezjson@1.14.0.0/src/facts/octets/held.bend as Held
import 0xc5e55043351cdf0f8efa120da1a9b207/src/facts/bools.bend as Bools
import ../../src/unicode.bend as U
import ./Characters.bend as Chars
import ./Words.bend as Words

# a bit of a word, counted from the lowest
def at(n: Nat, w: Word(n), k: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          match k:
            case 0n:
              b
            case 1n+k:
              at(p, t, k)

# a bit of a number
def bit(u: U32, k: Nat) -> Bool:
  match u:
    case U32{w}:
      at(32n, w, k)

# whether adding 127 to what an octet differs from 92 by carries into its high
# bit
def carried(+o: U32) -> Bool:
  Bool.or(Bool.xor(True{}, bit(o, 6n)), Bool.or(Bool.xor(False{}, bit(o, 5n)),
    Bool.or(Bool.xor(True{}, bit(o, 4n)), Bool.or(Bool.xor(True{}, bit(o, 3n)),
      Bool.or(Bool.xor(True{}, bit(o, 2n)), Bool.or(Bool.xor(False{}, bit(o, 1n)),
        Bool.or(Bool.xor(False{}, bit(o, 0n)), False{})))))))

# an octet that carries is not 92
def other(
  +o: U32,
  c: Bool,
  +e: {U32.is_eq(o, 92) == c : Bool},
  h: {carried(o) == True{} : Bool}
) -> {U32.is_eq(o, 92) == False{} : Bool}:
  match c:
    case False{}:
      e
    case True{}:
      same = Equal.cong(U32, Bool, w => carried(w), o, 92, Words.equal(o, 92, e))
      Empty.absurd({U32.is_eq(o, 92) == False{} : Bool},
        Bools.impossible(Equal.trans(Bool, False{}, carried(o), True{}, Equal.sym(Bool, carried(o), False{}, same), h)))

# such an octet, if ASCII, leaves a reading between characters
def plain(
  +o: U32,
  lt: {U32.is_lt(o, 128) == True{} : Bool},
  h: {carried(o) == True{} : Bool}
) -> {U.step(U.Between{}, o) == U.Between{} : U.State}:
  e = other(o, U32.is_eq(o, 92), {==}, h)
  Equal.trans(U.State, U.lead(o), U.pick(U32.is_eq(o, 92), U.Slash{}, U.Between{}), U.Between{},
    Equal.cong(Bool, U.State, x => U.lead.on(x, o), U32.is_lt(o, 128), True{}, lt),
    Chars.no(U32.is_eq(o, 92), U.Slash{}, U.Between{}, e))

# four octets that each leave it there, one after another
def four(
  +a: U32,
  +b: U32,
  +c: U32,
  +d: U32,
  ea: {U.step(U.Between{}, a) == U.Between{} : U.State},
  eb: {U.step(U.Between{}, b) == U.Between{} : U.State},
  ec: {U.step(U.Between{}, c) == U.Between{} : U.State},
  ed: {U.step(U.Between{}, d) == U.Between{} : U.State}
) -> {U.step(U.step(U.step(U.step(U.Between{}, a), b), c), d) == U.Between{} : U.State}:
  %Equal.sym(U.State, U.step(U.Between{}, a), U.Between{}, ea) :
    {U.step(U.step(U.step(_, b), c), d) == U.Between{} : U.State}
  %Equal.sym(U.State, U.step(U.Between{}, b), U.Between{}, eb) : {U.step(U.step(_, c), d) == U.Between{} : U.State}
  %Equal.sym(U.State, U.step(U.Between{}, c), U.Between{}, ec) : {U.step(_, d) == U.Between{} : U.State}
  ed

# no octet of a word that passes the first test has its high bit
def low(
  +word: U32,
  +k: Nat,
  e: {U32.is_eq(U32.and(2155905152, word), 0) == True{} : Bool}
) -> {bit(U32.and(2155905152, word), k) == bit(0, k) : Bool}:
  Equal.cong(U32, Bool, x => bit(x, k), U32.and(2155905152, word), 0, Words.equal(U32.and(2155905152, word), 0, e))

# and each of one that passes the second carries
def high(
  +word: U32,
  +k: Nat,
  e: {U32.is_eq(U32.and(2155905152, U32.add(2139062143, U32.xor(1549556828, word))), 2155905152) == True{} : Bool}
) -> {bit(U32.and(2155905152, U32.add(2139062143, U32.xor(1549556828, word))), k) == bit(2155905152, k) : Bool}:
  Equal.cong(U32, Bool, x => bit(x, k), U32.and(2155905152, U32.add(2139062143, U32.xor(1549556828, word))),
    2155905152, Words.equal(U32.and(2155905152, U32.add(2139062143, U32.xor(1549556828, word))), 2155905152, e))

# a word that is all plain leaves a reading between characters
def clean(
  word: U32,
  e: {U.clean(word) == True{} : Bool}
) -> {U.four(U.Between{}, word) == U.Between{} : U.State}:
  match word:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4,
      WCon{+b5, WCon{+b6, WCon{True{}, WCon{+b8, WCon{+b9, WCon{+b10,
      WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15,
      WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20,
      WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25,
      WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +w = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4,
        WCon{b5, WCon{b6, WCon{True{}, WCon{b8, WCon{b9, WCon{b10,
        WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16,
        WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22,
        WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28,
        WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      Empty.absurd({U.four(U.Between{}, w) == U.Between{} : U.State},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, low(w, 7n,
          Chars.fst(U32.is_eq(U32.and(2155905152, w), 0),
            U32.is_eq(U32.and(2155905152, U32.add(2139062143, U32.xor(1549556828, w))), 2155905152), e)))))
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4,
      WCon{+b5, WCon{+b6, WCon{False{}, WCon{+b8, WCon{+b9,
      WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14,
      WCon{True{}, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19,
      WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24,
      WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29,
      WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +w = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4,
        WCon{b5, WCon{b6, WCon{False{}, WCon{b8, WCon{b9, WCon{b10,
        WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{True{},
        WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21,
        WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27,
        WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      Empty.absurd({U.four(U.Between{}, w) == U.Between{} : U.State},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, low(w, 15n,
          Chars.fst(U32.is_eq(U32.and(2155905152, w), 0),
            U32.is_eq(U32.and(2155905152, U32.add(2139062143, U32.xor(1549556828, w))), 2155905152), e)))))
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4,
      WCon{+b5, WCon{+b6, WCon{False{}, WCon{+b8, WCon{+b9,
      WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14,
      WCon{False{}, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19,
      WCon{+b20, WCon{+b21, WCon{+b22, WCon{True{}, WCon{+b24,
      WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29,
      WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +w = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4,
        WCon{b5, WCon{b6, WCon{False{}, WCon{b8, WCon{b9, WCon{b10,
        WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{False{},
        WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21,
        WCon{b22, WCon{True{}, WCon{b24, WCon{b25, WCon{b26,
        WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      Empty.absurd({U.four(U.Between{}, w) == U.Between{} : U.State},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, low(w, 23n,
          Chars.fst(U32.is_eq(U32.and(2155905152, w), 0),
            U32.is_eq(U32.and(2155905152, U32.add(2139062143, U32.xor(1549556828, w))), 2155905152), e)))))
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4,
      WCon{+b5, WCon{+b6, WCon{False{}, WCon{+b8, WCon{+b9,
      WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14,
      WCon{False{}, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19,
      WCon{+b20, WCon{+b21, WCon{+b22, WCon{False{}, WCon{+b24,
      WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29,
      WCon{+b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +w = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4,
        WCon{b5, WCon{b6, WCon{False{}, WCon{b8, WCon{b9, WCon{b10,
        WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{False{},
        WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21,
        WCon{b22, WCon{False{}, WCon{b24, WCon{b25, WCon{b26,
        WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      Empty.absurd({U.four(U.Between{}, w) == U.Between{} : U.State},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, low(w, 31n,
          Chars.fst(U32.is_eq(U32.and(2155905152, w), 0),
            U32.is_eq(U32.and(2155905152, U32.add(2139062143, U32.xor(1549556828, w))), 2155905152), e)))))
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4,
      WCon{+b5, WCon{+b6, WCon{False{}, WCon{+b8, WCon{+b9,
      WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14,
      WCon{False{}, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19,
      WCon{+b20, WCon{+b21, WCon{+b22, WCon{False{}, WCon{+b24,
      WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29,
      WCon{+b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +w = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4,
        WCon{b5, WCon{b6, WCon{False{}, WCon{b8, WCon{b9, WCon{b10,
        WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{False{},
        WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21,
        WCon{b22, WCon{False{}, WCon{b24, WCon{b25, WCon{b26,
        WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} : U32}
      +h = Chars.snd(U32.is_eq(U32.and(2155905152, w), 0),
        U32.is_eq(U32.and(2155905152, U32.add(2139062143, U32.xor(1549556828, w))), 2155905152), e)
      four(U.octet(w, 0n), U.octet(w, 8n), U.octet(w, 16n), U.octet(w, 24n),
        plain(U.octet(w, 0n), {==}, high(w, 7n, h)),
        plain(U.octet(w, 8n), {==}, high(w, 15n, h)),
        plain(U.octet(w, 16n), {==}, high(w, 23n, h)),
        plain(U.octet(w, 24n), {==}, high(w, 31n, h)))

# looking at a word as a whole is looking at its four octets
def between(
  plain: Bool,
  +word: U32,
  e: {U.clean(word) == plain : Bool}
) -> {U.four.between(plain, word) == U.four(U.Between{}, word) : U.State}:
  match plain:
    case True{}:
      Equal.sym(U.State, U.four(U.Between{}, word), U.Between{}, clean(word, e))
    case False{}:
      {==}

# whatever a reading stands at
def quad(state: U.State, +word: U32) -> {U.quad(state, word) == U.four(state, word) : U.State}:
  match state:
    case U.Between{}:
      between(U.clean(word), word, {==})
    case U.One{}:
      {==}
    case U.Two{}:
      {==}
    case U.Three{}:
      {==}
    case U.AfterE0{}:
      {==}
    case U.AfterED{}:
      {==}
    case U.AfterF0{}:
      {==}
    case U.AfterF4{}:
      {==}
    case U.Slash{}:
      {==}
    case U.Code{}:
      {==}
    case U.CodeD{}:
      {==}
    case U.High2{}:
      {==}
    case U.High1{}:
      {==}
    case U.Paired{}:
      {==}
    case U.PairedSlash{}:
      {==}
    case U.PairedCode{}:
      {==}
    case U.PairedD{}:
      {==}
    case U.Bad{}:
      {==}

# no bit set
def zero(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{False{}, zero(p)}

# adding nothing changes nothing
def add_zero(n: Nat, w: Word(n)) -> {Word.adc(n, w, zero(n), False{}, False{}) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{b, +t}:
          match b:
            case False{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.adc(p, t, zero(p), False{}, False{}), t,
                add_zero(p, t))
            case True{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, Word.adc(p, t, zero(p), False{}, False{}), t,
                add_zero(p, t))

# nor does any bit survive a mask of nothing
def and_zero(n: Nat, w: Word(n)) -> {Word.and(n, w, zero(n)) == zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{b, +t}:
          match b:
            case False{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.and(p, t, zero(p)), zero(p), and_zero(p, t))
            case True{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.and(p, t, zero(p)), zero(p), and_zero(p, t))

# two bits either way round
def bools(x: Bool, y: Bool) -> {Bool.and(y, x) == Bool.and(x, y) : Bool}:
  match x y:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}


# a mask either way round
def and_comm(n: Nat, a: Word(n), b: Word(n)) -> {Word.and(n, a, b) == Word.and(n, b, a) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +both = {Bool.and(y, x) : Bool}
          %bools(x, y) : {WCon{_, Word.and(p, at, bt)} == WCon{Bool.and(y, x), Word.and(p, bt, at)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), w => WCon{both, w}, Word.and(p, at, bt), Word.and(p, bt, at),
            and_comm(p, at, bt))

# and of any two numbers
def swapped(a: U32, b: U32) -> {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, x, y), Word.and(32n, y, x), and_comm(32n, x, y))


# an octet of a word, however the mask is written
def octet_same(+word: U32, +up: Nat) -> {U32.and(U32.shrn(word, up), 255) == U.octet(word, up) : U32}:
  swapped(U32.shrn(word, up), 255)

# the place of an octet: which of its word's four it is, and the word
def place(a: Bool, b: Bool, hi: Word(30n)) -> U32:
  U32{WCon{a, WCon{b, hi}}}

# one more than the number of words
def next(hi: Word(30n)) -> Word(30n):
  Word.adc(30n, hi, zero(30n), False{}, True{})

# the place after the first of a word's
def after_first(+hi: Word(30n)) -> {U32.add(place(False{}, False{}, hi), 1) == place(True{}, False{}, hi) : U32}:
  Equal.cong(Word(30n), U32, w => place(True{}, False{}, w), Word.adc(30n, hi, zero(30n), False{}, False{}), hi,
    add_zero(30n, hi))

# the place after the second of a word's
def after_second(+hi: Word(30n)) -> {U32.add(place(True{}, False{}, hi), 1) == place(False{}, True{}, hi) : U32}:
  Equal.cong(Word(30n), U32, w => place(False{}, True{}, w), Word.adc(30n, hi, zero(30n), False{}, False{}), hi,
    add_zero(30n, hi))

# the place after the third of a word's
def after_third(+hi: Word(30n)) -> {U32.add(place(False{}, True{}, hi), 1) == place(True{}, True{}, hi) : U32}:
  Equal.cong(Word(30n), U32, w => place(True{}, True{}, w), Word.adc(30n, hi, zero(30n), False{}, False{}), hi,
    add_zero(30n, hi))

# after the last comes the first of the next
def after_fourth(hi: Word(30n)) -> {U32.add(place(True{}, True{}, hi), 1) == place(False{}, False{}, next(hi)) : U32}:
  {==}

# as it does four places on from the first
def four_on(hi: Word(30n)) -> {U32.add(place(False{}, False{}, hi), 4) == place(False{}, False{}, next(hi)) : U32}:
  match hi:
    case WCon{h, t}:
      match h:
        case False{}:
          {==}
        case True{}:
          {==}

# by the two low bits alone
def masked(
  a: Bool,
  b: Bool,
  hi: Word(30n)
) -> {Octets.shift(place(a, b, hi)) == U32.to_nat(U32.mul(U32{WCon{a, WCon{b, zero(30n)}}}, 8)) : Nat}:
  match a b:
    case False{} False{}:
      Equal.cong(Word(30n), Nat, w => U32.to_nat(U32.mul(U32{WCon{False{}, WCon{False{}, w}}}, 8)),
        Word.and(30n, hi, zero(30n)), zero(30n), and_zero(30n, hi))
    case False{} True{}:
      Equal.cong(Word(30n), Nat, w => U32.to_nat(U32.mul(U32{WCon{False{}, WCon{True{}, w}}}, 8)),
        Word.and(30n, hi, zero(30n)), zero(30n), and_zero(30n, hi))
    case True{} False{}:
      Equal.cong(Word(30n), Nat, w => U32.to_nat(U32.mul(U32{WCon{True{}, WCon{False{}, w}}}, 8)),
        Word.and(30n, hi, zero(30n)), zero(30n), and_zero(30n, hi))
    case True{} True{}:
      Equal.cong(Word(30n), Nat, w => U32.to_nat(U32.mul(U32{WCon{True{}, WCon{True{}, w}}}, 8)),
        Word.and(30n, hi, zero(30n)), zero(30n), and_zero(30n, hi))


# how far up in its word the octet at a place is
def up(
  +a: Bool,
  +b: Bool,
  +hi: Word(30n),
  +n: Nat,
  e: {U32.to_nat(U32.mul(U32{WCon{a, WCon{b, zero(30n)}}}, 8)) == n : Nat}
) -> {Octets.shift(place(a, b, hi)) == n : Nat}:
  Equal.trans(Nat, Octets.shift(place(a, b, hi)), U32.to_nat(U32.mul(U32{WCon{a, WCon{b, zero(30n)}}}, 8)), n,
    masked(a, b, hi), e)

# what a tree has at a word
def word_at(tree: Held.Tree, +i: U32) -> U32:
  Held.got(Array.get(U32, Held.held(tree), i))

# the octet at a place is that part of its word
def read_at(
  +tree: Held.Tree,
  +a: Bool,
  +b: Bool,
  +hi: Word(30n),
  +n: Nat,
  e: {Octets.shift(place(a, b, hi)) == n : Nat}
) -> {Held.octet(tree, place(a, b, hi))
    == U.octet(word_at(tree, U32.shrn(place(False{}, False{}, hi), 2n)), n) : U32}:
  +i = {U32.shrn(place(False{}, False{}, hi), 2n) : U32}
  %e : {Held.octet(tree, place(a, b, hi)) == U.octet(word_at(tree, i), _) : U32}
  %Held.get_same(tree, i) :
    {Held.got(Octets.peek.of(Octets.shift(place(a, b, hi)), _))
      == U.octet(word_at(tree, i), Octets.shift(place(a, b, hi))) : U32}
  octet_same(word_at(tree, i), Octets.shift(place(a, b, hi)))

# the octets still in the words, one at a time
def go(
  +tree: Held.Tree,
  left: Nat,
  +from: U32,
  +state: U.State
) -> {U.scan.go(left, Octets.peek(Held.held(tree), from), from, state)
    == (Held.held(tree), U.done(U.run(Held.octets(tree, left, from), state))) : Array<U32> & Bool}:
  match left:
    case 0n:
      %Held.peek_same(tree, from) :
        {U.scan.go(0n, _, from, state)
          == (Held.held(tree), U.done(U.run(Held.octets(tree, 0n, from), state))) : Array<U32> & Bool}
      {==}
    case 1n++more:
      %Held.peek_same(tree, from) :
        {U.scan.go(1n+more, _, from, state)
          == (Held.held(tree), U.done(U.run(Held.octets(tree, 1n+more, from), state))) : Array<U32> & Bool}
      go(tree, more, U32.add(from, 1), U.step(state, Held.octet(tree, from)))

# a word's first place
def start(hi: Word(30n)) -> U32:
  place(False{}, False{}, hi)

# reading on from it, its word just read
def by_words(+tree: Held.Tree, left: Nat, +hi: Word(30n), state: U.State) -> Array<U32> & Bool:
  U.scan.words(left, (Held.held(tree), word_at(tree, U32.shrn(start(hi), 2n))), start(hi), state)

# reading on from it an octet at a time
def by_octets(+tree: Held.Tree, left: Nat, +hi: Word(30n), state: U.State) -> Array<U32> & Bool:
  U.scan.go(left, Octets.peek(Held.held(tree), start(hi)), start(hi), state)

# reading on from it, its word still to read
def from_word(+tree: Held.Tree, left: Nat, +hi: Word(30n), state: U.State) -> Array<U32> & Bool:
  U.scan.words(left, Array.get(U32, Held.held(tree), U32.shrn(start(hi), 2n)), start(hi), state)

# what that is to come to
def spoken(+tree: Held.Tree, left: Nat, +hi: Word(30n), state: U.State) -> Array<U32> & Bool:
  (Held.held(tree), U.done(U.run(Held.octets(tree, left, start(hi)), state)))

# fewer than four left are read one at a time
def rest(
  +tree: Held.Tree,
  +left: Nat,
  +hi: Word(30n),
  +state: U.State,
  e: {by_words(tree, left, hi, state) == by_octets(tree, left, hi, state) : Array<U32> & Bool}
) -> {from_word(tree, left, hi, state) == spoken(tree, left, hi, state) : Array<U32> & Bool}:
  +from = {place(False{}, False{}, hi) : U32}
  %Held.get_same(tree, U32.shrn(from, 2n)) :
    {U.scan.words(left, _, from, state) == (Held.held(tree), U.done(U.run(Held.octets(tree, left, from), state)))
      : Array<U32> & Bool}
  Equal.trans(Array<U32> & Bool,
    U.scan.words(left, (Held.held(tree), word_at(tree, U32.shrn(from, 2n))), from, state),
    U.scan.go(left, Octets.peek(Held.held(tree), from), from, state),
    (Held.held(tree), U.done(U.run(Held.octets(tree, left, from), state))),
    e, go(tree, left, from, state))

# the four octets of a word, as a tree reads them
def quartet(
  +tree: Held.Tree,
  +hi: Word(30n),
  +more: Nat
) -> {Held.octets(tree, 1n+1n+1n+1n+more, place(False{}, False{}, hi))
    == U.octet(word_at(tree, U32.shrn(place(False{}, False{}, hi), 2n)), 0n)
      <> U.octet(word_at(tree, U32.shrn(place(False{}, False{}, hi), 2n)), 8n)
      <> U.octet(word_at(tree, U32.shrn(place(False{}, False{}, hi), 2n)), 16n)
      <> U.octet(word_at(tree, U32.shrn(place(False{}, False{}, hi), 2n)), 24n)
      <> Held.octets(tree, more, place(False{}, False{}, next(hi))) : List<&2, U32>}:
  +w = {word_at(tree, U32.shrn(place(False{}, False{}, hi), 2n)) : U32}
  +p1 = {place(True{}, False{}, hi) : U32}
  +p2 = {place(False{}, True{}, hi) : U32}
  +p3 = {place(True{}, True{}, hi) : U32}
  +p4 = {place(False{}, False{}, next(hi)) : U32}
  %read_at(tree, False{}, False{}, hi, 0n, up(False{}, False{}, hi, 0n, {==})) :
    {Held.octets(tree, 1n+1n+1n+1n+more, place(False{}, False{}, hi))
      == _ <> U.octet(w, 8n) <> U.octet(w, 16n) <> U.octet(w, 24n) <> Held.octets(tree, more, p4) : List<&2, U32>}
  %read_at(tree, True{}, False{}, hi, 8n, up(True{}, False{}, hi, 8n, {==})) :
    {Held.octets(tree, 1n+1n+1n+1n+more, place(False{}, False{}, hi))
      == Held.octet(tree, place(False{}, False{}, hi)) <> _ <> U.octet(w, 16n) <> U.octet(w, 24n)
        <> Held.octets(tree, more, p4) : List<&2, U32>}
  %read_at(tree, False{}, True{}, hi, 16n, up(False{}, True{}, hi, 16n, {==})) :
    {Held.octets(tree, 1n+1n+1n+1n+more, place(False{}, False{}, hi))
      == Held.octet(tree, place(False{}, False{}, hi)) <> Held.octet(tree, p1) <> _ <> U.octet(w, 24n)
        <> Held.octets(tree, more, p4) : List<&2, U32>}
  %read_at(tree, True{}, True{}, hi, 24n, up(True{}, True{}, hi, 24n, {==})) :
    {Held.octets(tree, 1n+1n+1n+1n+more, place(False{}, False{}, hi))
      == Held.octet(tree, place(False{}, False{}, hi)) <> Held.octet(tree, p1) <> Held.octet(tree, p2) <> _
        <> Held.octets(tree, more, p4) : List<&2, U32>}
  %Equal.sym(U32, U32.add(place(False{}, False{}, hi), 1), p1, after_first(hi)) :
    {Held.octet(tree, place(False{}, False{}, hi)) <> Held.octets(tree, 1n+1n+1n+more, _)
      == Held.octet(tree, place(False{}, False{}, hi)) <> Held.octet(tree, p1) <> Held.octet(tree, p2)
        <> Held.octet(tree, p3) <> Held.octets(tree, more, p4) : List<&2, U32>}
  %Equal.sym(U32, U32.add(p1, 1), p2, after_second(hi)) :
    {Held.octet(tree, place(False{}, False{}, hi)) <> Held.octet(tree, p1) <> Held.octets(tree, 1n+1n+more, _)
      == Held.octet(tree, place(False{}, False{}, hi)) <> Held.octet(tree, p1) <> Held.octet(tree, p2)
        <> Held.octet(tree, p3) <> Held.octets(tree, more, p4) : List<&2, U32>}
  %Equal.sym(U32, U32.add(p2, 1), p3, after_third(hi)) :
    {Held.octet(tree, place(False{}, False{}, hi)) <> Held.octet(tree, p1) <> Held.octet(tree, p2)
        <> Held.octets(tree, 1n+more, _)
      == Held.octet(tree, place(False{}, False{}, hi)) <> Held.octet(tree, p1) <> Held.octet(tree, p2)
        <> Held.octet(tree, p3) <> Held.octets(tree, more, p4) : List<&2, U32>}
  %Equal.sym(U32, U32.add(p3, 1), p4, after_fourth(hi)) :
    {Held.octet(tree, place(False{}, False{}, hi)) <> Held.octet(tree, p1) <> Held.octet(tree, p2)
        <> Held.octet(tree, p3) <> Held.octets(tree, more, _)
      == Held.octet(tree, place(False{}, False{}, hi)) <> Held.octet(tree, p1) <> Held.octet(tree, p2)
        <> Held.octet(tree, p3) <> Held.octets(tree, more, p4) : List<&2, U32>}
  {==}

# a word at a time from a word's first place
def words(
  +tree: Held.Tree,
  left: Nat,
  +hi: Word(30n),
  +state: U.State
) -> {U.scan.words(left, Array.get(U32, Held.held(tree), U32.shrn(place(False{}, False{}, hi), 2n)),
      place(False{}, False{}, hi), state)
    == (Held.held(tree), U.done(U.run(Held.octets(tree, left, place(False{}, False{}, hi)), state)))
      : Array<U32> & Bool}:
  match left:
    case 0n:
      rest(tree, 0n, hi, state, {==})
    case 1n+0n:
      rest(tree, 1n, hi, state, {==})
    case 1n+1n+0n:
      rest(tree, 2n, hi, state, {==})
    case 1n+1n+1n+0n:
      rest(tree, 3n, hi, state, {==})
    case 1n+1n+1n+1n++more:
      +from = {place(False{}, False{}, hi) : U32}
      +w = {word_at(tree, U32.shrn(from, 2n)) : U32}
      %Held.get_same(tree, U32.shrn(from, 2n)) :
        {U.scan.words(1n+1n+1n+1n+more, _, from, state)
          == (Held.held(tree), U.done(U.run(Held.octets(tree, 1n+1n+1n+1n+more, from), state))) : Array<U32> & Bool}
      %Equal.sym(List<&2, U32>, Held.octets(tree, 1n+1n+1n+1n+more, from),
        U.octet(w, 0n) <> U.octet(w, 8n) <> U.octet(w, 16n) <> U.octet(w, 24n)
          <> Held.octets(tree, more, place(False{}, False{}, next(hi))), quartet(tree, hi, more)) :
        {U.scan.words(1n+1n+1n+1n+more, (Held.held(tree), w), from, state)
          == (Held.held(tree), U.done(U.run(_, state))) : Array<U32> & Bool}
      %Equal.sym(U32, U32.add(from, 4), place(False{}, False{}, next(hi)), four_on(hi)) :
        {U.scan.words(more, Array.get(U32, Held.held(tree), U32.shrn(_, 2n)), _, U.quad(state, w))
          == (Held.held(tree), U.done(U.run(Held.octets(tree, more, place(False{}, False{}, next(hi))),
            U.four(state, w)))) : Array<U32> & Bool}
      %Equal.sym(U.State, U.quad(state, w), U.four(state, w), quad(state, w)) :
        {U.scan.words(more, Array.get(U32, Held.held(tree), U32.shrn(place(False{}, False{}, next(hi)), 2n)),
            place(False{}, False{}, next(hi)), _)
          == (Held.held(tree), U.done(U.run(Held.octets(tree, more, place(False{}, False{}, next(hi))),
            U.four(state, w)))) : Array<U32> & Bool}
      words(tree, more, next(hi), U.four(state, w))

# the octets of a body whose words some tree says
def held(
  +len: U32,
  +tree: Held.Tree
) -> {U.scan(len, Held.held(tree)) == (Held.held(tree), U.holds(Octets.octets(len, Held.held(tree)))) : Array<U32> &
  Bool}:
  +n = {U32.to_nat(len) : Nat}
  same = Equal.trans(List<&2, U32>, Held.octets(tree, n, 0),
    Octets.octets.go(n, (Held.held(tree), Held.octet(tree, 0)), 0), Octets.octets(len, Held.held(tree)),
    Held.octets_same.go(tree, n, 0),
    Equal.cong(Array<U32> & U32, List<&2, U32>, x => Octets.octets.go(n, x, 0), (Held.held(tree), Held.octet(tree, 0)),
      Octets.peek(Held.held(tree), 0), Held.peek_same(tree, 0)))
  %same : {U.scan(len, Held.held(tree)) == (Held.held(tree), U.done(U.run(_, U.Between{}))) : Array<U32> & Bool}
  words(tree, n, zero(30n), U.Between{})

# of any words
def scanned(
  +len: U32,
  -words: Array<U32>,
  found: Held.Held(words)
) -> {U.scan(len, words) == (words, U.holds(Octets.octets(len, words))) : Array<U32> & Bool}:
  (+tree, same) = found
  %same : {U.scan(len, _) == (_, U.holds(Octets.octets(len, _))) : Array<U32> & Bool}
  held(len, tree)
