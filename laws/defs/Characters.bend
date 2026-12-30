# What a body's octets may say: characters, as RFC 3629 (section 4) writes them
# in UTF-8, and JSON's escapes (RFC 8259, section 7) with no half of a surrogate
# pair alone
import Base

# one thing the octets say
type Piece is Data:
  # an ASCII octet that is no backslash
  Plain{a: U32}
  # a backslash and an ASCII octet that is no `u`
  Escape{a: U32}
  # `\u` and a first digit that is no `d`: the other digits follow as they are
  Hexed{a: U32}
  # `\ud` and a second digit below 8, which is no surrogate
  Dee{d: U32, a: U32}
  # the two halves of a surrogate pair, the first first
  Pair{d: U32, h: U32, x: U32, y: U32, e: U32, l: U32}
  # characters of two, three and four octets
  Duo{a: U32, b: U32}
  Trio{a: U32, b: U32, c: U32}
  Quad{a: U32, b: U32, c: U32, d: U32}

# whether an octet is from `low` to `high`
def among(+octet: U32, low: U32, high: U32) -> Bool:
  Bool.not(Bool.or(U32.is_lt(octet, low), U32.is_lt(high, octet)))

# a hex digit
def hex(+octet: U32) -> Bool:
  Bool.or(among(octet, 48, 57), Bool.or(among(octet, 97, 102), among(octet, 65, 70)))

# `d` or `D`
def dee(+octet: U32) -> Bool:
  Bool.or(U32.is_eq(octet, 100), U32.is_eq(octet, 68))

# 8, 9, a, b: the second digit of a first half
def first(+octet: U32) -> Bool:
  Bool.or(among(octet, 56, 57), Bool.or(among(octet, 97, 98), among(octet, 65, 66)))

# c, d, e, f: the second digit of a second half
def second(+octet: U32) -> Bool:
  Bool.or(among(octet, 99, 102), among(octet, 67, 70))

# an octet that only goes on with a character
def on(+octet: U32) -> Bool:
  among(octet, 128, 191)

# the first of two octets: C2 to DF
def lead2(+a: U32) -> Bool:
  Bool.and(Bool.not(U32.is_lt(a, 128)),
    Bool.and(Bool.not(U32.is_lt(a, 194)), U32.is_lt(a, 224)))

# the first of three that any octet may follow: E1 to EC, EE and EF
def lead3(+a: U32) -> Bool:
  Bool.and(Bool.not(U32.is_lt(a, 128)),
    Bool.and(Bool.not(U32.is_lt(a, 194)),
      Bool.and(Bool.not(U32.is_lt(a, 224)),
        Bool.and(Bool.not(U32.is_eq(a, 224)),
          Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240))))))

# the first of four that any octet may follow: F1 to F3
def lead4(+a: U32) -> Bool:
  Bool.and(Bool.not(U32.is_lt(a, 128)),
    Bool.and(Bool.not(U32.is_lt(a, 194)),
      Bool.and(Bool.not(U32.is_lt(a, 224)),
        Bool.and(Bool.not(U32.is_eq(a, 224)),
          Bool.and(Bool.not(U32.is_eq(a, 237)),
            Bool.and(Bool.not(U32.is_lt(a, 240)),
              Bool.and(Bool.not(U32.is_eq(a, 240)),
                Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))))))))))

# one of two
def either(c: Bool, yes: Bool, no: Bool) -> Bool:
  match c:
    case True{}:
      yes
    case False{}:
      no

# whether a piece is what it says: E0, ED, F0 and F4 allow only some second
# octets, so that nothing is written longer than it need be, is a surrogate or
# is past U+10FFFF
def good(piece: Piece) -> Bool:
  match piece:
    case Plain{+a}:
      Bool.and(U32.is_lt(a, 128), Bool.not(U32.is_eq(a, 92)))
    case Escape{+a}:
      Bool.and(U32.is_lt(a, 128), Bool.not(U32.is_eq(a, 117)))
    case Hexed{+a}:
      Bool.and(hex(a), Bool.not(dee(a)))
    case Dee{d, +a}:
      Bool.and(dee(d), Bool.and(hex(a), Bool.and(Bool.not(first(a)), Bool.not(second(a)))))
    case Pair{d, h, x, y, e, l}:
      Bool.and(dee(d), Bool.and(first(h), Bool.and(hex(x), Bool.and(hex(y),
        Bool.and(dee(e), second(l))))))
    case Duo{a, b}:
      Bool.and(lead2(a), on(b))
    case Trio{+a, +b, c}:
      Bool.and(either(U32.is_eq(a, 224), among(b, 160, 191),
        either(U32.is_eq(a, 237), among(b, 128, 159), Bool.and(lead3(a), on(b)))), on(c))
    case Quad{+a, +b, c, d}:
      Bool.and(either(U32.is_eq(a, 240), among(b, 144, 191),
        either(U32.is_eq(a, 244), among(b, 128, 143), Bool.and(lead4(a), on(b)))),
        Bool.and(on(c), on(d)))

# the octets that say some pieces
def render(pieces: List<&2, Piece>) -> List<&2, U32>:
  match pieces:
    case Nil{}:
      Nil{}
    case Con{Plain{a}, more}:
      a <> render(more)
    case Con{Escape{a}, more}:
      92 <> a <> render(more)
    case Con{Hexed{a}, more}:
      92 <> 117 <> a <> render(more)
    case Con{Dee{d, a}, more}:
      92 <> 117 <> d <> a <> render(more)
    case Con{Pair{d, h, x, y, e, l}, more}:
      92 <> 117 <> d <> h <> x <> y <> 92 <> 117 <> e <> l <> render(more)
    case Con{Duo{a, b}, more}:
      a <> b <> render(more)
    case Con{Trio{a, b, c}, more}:
      a <> b <> c <> render(more)
    case Con{Quad{a, b, c, d}, more}:
      a <> b <> c <> d <> render(more)

# whether every piece is good
def all(pieces: List<&2, Piece>) -> Bool:
  match pieces:
    case Nil{}:
      True{}
    case Con{piece, more}:
      Bool.and(good(piece), all(more))

# that some good pieces say these octets
def Said(octets: List<&2, U32>) -> Type:
  &pieces: List<&2, Piece> -> &_: {render(pieces) == octets : List<&2, U32>}
    -> {all(pieces) == True{} : Bool}
