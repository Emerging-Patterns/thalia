# that what `Unicode.holds` takes is what some good pieces say
import Base
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/bools.bend as Bools
import ../../laws/defs/Characters.bend as C
import ../../src/unicode.bend as U
import ./Characters.bend as Chars
import ./Words.bend as Words

# one of two types
def Pick(c: Bool, A: Type, B: Type) -> Type:
  match c:
    case True{}:
      A
    case False{}:
      B

# what must follow for a reading in a state to end between characters
def Goal(l: List<&2, U32>, s: U.State) -> Type:
  match l:
    case Nil{}:
      match s:
        case U.Between{}:
          C.Said(Nil{})
        case U.One{}:
          Empty
        case U.Two{}:
          Empty
        case U.Three{}:
          Empty
        case U.AfterE0{}:
          Empty
        case U.AfterED{}:
          Empty
        case U.AfterF0{}:
          Empty
        case U.AfterF4{}:
          Empty
        case U.Slash{}:
          Empty
        case U.Code{}:
          Empty
        case U.CodeD{}:
          Empty
        case U.High2{}:
          Empty
        case U.High1{}:
          Empty
        case U.Paired{}:
          Empty
        case U.PairedSlash{}:
          Empty
        case U.PairedCode{}:
          Empty
        case U.PairedD{}:
          Empty
        case U.Bad{}:
          Empty
    case Con{+b, +m}:
      match s:
        case U.Between{}:
          C.Said(b <> m)
        case U.One{}:
          &_: {C.on(b) == True{} : Bool} -> C.Said(m)
        case U.Two{}:
          &_: {C.on(b) == True{} : Bool} -> Goal(m, U.One{})
        case U.Three{}:
          &_: {C.on(b) == True{} : Bool} -> Goal(m, U.Two{})
        case U.AfterE0{}:
          &_: {C.among(b, 160, 191) == True{} : Bool} -> Goal(m, U.One{})
        case U.AfterED{}:
          &_: {C.among(b, 128, 159) == True{} : Bool} -> Goal(m, U.One{})
        case U.AfterF0{}:
          &_: {C.among(b, 144, 191) == True{} : Bool} -> Goal(m, U.Two{})
        case U.AfterF4{}:
          &_: {C.among(b, 128, 143) == True{} : Bool} -> Goal(m, U.Two{})
        case U.Slash{}:
          Pick(U32.is_eq(b, 117), Goal(m, U.Code{}), &_: {U32.is_lt(b, 128) == True{} : Bool} -> C.Said(m))
        case U.Code{}:
          Pick(C.dee(b), Goal(m, U.CodeD{}), &_: {C.hex(b) == True{} : Bool} -> C.Said(m))
        case U.CodeD{}:
          Pick(C.first(b), Goal(m, U.High2{}), &_: {C.second(b) == False{} : Bool}
            -> &_: {C.hex(b) == True{} : Bool} -> C.Said(m))
        case U.High2{}:
          &_: {C.hex(b) == True{} : Bool} -> Goal(m, U.High1{})
        case U.High1{}:
          &_: {C.hex(b) == True{} : Bool} -> Goal(m, U.Paired{})
        case U.Paired{}:
          &_: {U32.is_eq(b, 92) == True{} : Bool} -> Goal(m, U.PairedSlash{})
        case U.PairedSlash{}:
          &_: {U32.is_eq(b, 117) == True{} : Bool} -> Goal(m, U.PairedCode{})
        case U.PairedCode{}:
          &_: {C.dee(b) == True{} : Bool} -> Goal(m, U.PairedD{})
        case U.PairedD{}:
          &_: {C.second(b) == True{} : Bool} -> C.Said(m)
        case U.Bad{}:
          Empty

# what a reading between characters needs is what some pieces say
def between(l: List<&2, U32>, g: Goal(l, U.Between{})) -> C.Said(l):
  match l:
    case Nil{}:
      g
    case Con{_, _}:
      g

# nothing ends a reading that went wrong
def never(more: List<&2, U32>, g: Goal(more, U.Bad{})) -> Empty:
  match more:
    case Nil{}:
      g
    case Con{_, _}:
      g

# a step that is taken or goes wrong was taken
def gate(
  c: Bool,
  t: U.State,
  more: List<&2, U32>,
  g: Goal(more, U.pick(c, t, U.Bad{}))
) -> &_: {c == True{} : Bool} -> Goal(more, t):
  match c:
    case True{}:
      ({==}, g)
    case False{}:
      Empty.absurd(&_: {False{} == True{} : Bool} -> Goal(more, t), never(more, g))

# a step that is taken to between characters, or goes wrong, was taken
def gated(
  c: Bool,
  more: List<&2, U32>,
  g: Goal(more, U.pick(c, U.Between{}, U.Bad{}))
) -> &_: {c == True{} : Bool} -> C.Said(more):
  match c:
    case True{}:
      ({==}, between(more, g))
    case False{}:
      Empty.absurd(&_: {False{} == True{} : Bool} -> C.Said(more), never(more, g))

# past an octet in One
def in_one(+b: U32, +more: List<&2, U32>, g: Goal(more, U.step(U.One{}, b))) -> Goal(b <> more, U.One{}):
  gated(U.within(b, 128, 191), more, g)

# past an octet in Two
def in_two(+b: U32, +more: List<&2, U32>, g: Goal(more, U.step(U.Two{}, b))) -> Goal(b <> more, U.Two{}):
  gate(U.within(b, 128, 191), U.One{}, more, g)

# past an octet in Three
def in_three(+b: U32, +more: List<&2, U32>, g: Goal(more, U.step(U.Three{}, b))) -> Goal(b <> more, U.Three{}):
  gate(U.within(b, 128, 191), U.Two{}, more, g)

# past an octet in AfterE0
def in_aftere0(+b: U32, +more: List<&2, U32>, g: Goal(more, U.step(U.AfterE0{}, b))) -> Goal(b <> more, U.AfterE0{}):
  gate(U.within(b, 160, 191), U.One{}, more, g)

# past an octet in AfterED
def in_aftered(+b: U32, +more: List<&2, U32>, g: Goal(more, U.step(U.AfterED{}, b))) -> Goal(b <> more, U.AfterED{}):
  gate(U.within(b, 128, 159), U.One{}, more, g)

# past an octet in AfterF0
def in_afterf0(+b: U32, +more: List<&2, U32>, g: Goal(more, U.step(U.AfterF0{}, b))) -> Goal(b <> more, U.AfterF0{}):
  gate(U.within(b, 144, 191), U.Two{}, more, g)

# past an octet in AfterF4
def in_afterf4(+b: U32, +more: List<&2, U32>, g: Goal(more, U.step(U.AfterF4{}, b))) -> Goal(b <> more, U.AfterF4{}):
  gate(U.within(b, 128, 143), U.Two{}, more, g)

# past an octet in High2
def in_high2(+b: U32, +more: List<&2, U32>, g: Goal(more, U.step(U.High2{}, b))) -> Goal(b <> more, U.High2{}):
  gate(U.hex(b), U.High1{}, more, g)

# past an octet in High1
def in_high1(+b: U32, +more: List<&2, U32>, g: Goal(more, U.step(U.High1{}, b))) -> Goal(b <> more, U.High1{}):
  gate(U.hex(b), U.Paired{}, more, g)

# past an octet in Paired
def in_paired(+b: U32, +more: List<&2, U32>, g: Goal(more, U.step(U.Paired{}, b))) -> Goal(b <> more, U.Paired{}):
  gate(U32.is_eq(b, 92), U.PairedSlash{}, more, g)

# past an octet in PairedSlash
def in_pairedslash(
  +b: U32,
  +more: List<&2, U32>,
  g: Goal(more, U.step(U.PairedSlash{}, b))
) -> Goal(b <> more, U.PairedSlash{}):
  gate(U32.is_eq(b, 117), U.PairedCode{}, more, g)

# past an octet in PairedCode
def in_pairedcode(
  +b: U32,
  +more: List<&2, U32>,
  g: Goal(more, U.step(U.PairedCode{}, b))
) -> Goal(b <> more, U.PairedCode{}):
  gate(U.digit.d(b), U.PairedD{}, more, g)

# past an octet in PairedD
def in_pairedd(+b: U32, +more: List<&2, U32>, g: Goal(more, U.step(U.PairedD{}, b))) -> Goal(b <> more, U.PairedD{}):
  gated(U.digit.low(b), more, g)

# past an octet after a backslash, by whether it is `u`
def in_slash.on(
  c: Bool,
  +b: U32,
  +more: List<&2, U32>,
  g: Goal(more, U.pick(c, U.Code{}, U.pick(U32.is_lt(b, 128), U.Between{}, U.Bad{})))
) -> Pick(c, Goal(more, U.Code{}), &_: {U32.is_lt(b, 128) == True{} : Bool} -> C.Said(more)):
  match c:
    case True{}:
      g
    case False{}:
      gated(U32.is_lt(b, 128), more, g)

# past the first digit of an escape, by whether it is `d`
def in_code.on(
  c: Bool,
  +b: U32,
  +more: List<&2, U32>,
  g: Goal(more, U.pick(c, U.CodeD{}, U.pick(U.hex(b), U.Between{}, U.Bad{})))
) -> Pick(c, Goal(more, U.CodeD{}), &_: {C.hex(b) == True{} : Bool} -> C.Said(more)):
  match c:
    case True{}:
      g
    case False{}:
      gated(U.hex(b), more, g)

# past the second, when it is no first half: it is no second one either
def in_coded.low(
  c: Bool,
  +b: U32,
  +more: List<&2, U32>,
  g: Goal(more, U.pick(c, U.Bad{}, U.pick(U.hex(b), U.Between{}, U.Bad{})))
) -> &_: {c == False{} : Bool} -> &_: {C.hex(b) == True{} : Bool} -> C.Said(more):
  match c:
    case True{}:
      Empty.absurd(&_: {True{} == False{} : Bool} -> &_: {C.hex(b) == True{} : Bool} -> C.Said(more), never(more, g))
    case False{}:
      ({==}, gated(U.hex(b), more, g))

# past the second digit after `\ud`, by whether it is a first half
def in_coded.on(
  c: Bool,
  +b: U32,
  +more: List<&2, U32>,
  g: Goal(more, U.pick(c, U.High2{}, U.pick(U.digit.low(b), U.Bad{}, U.pick(U.hex(b), U.Between{}, U.Bad{}))))
) -> Pick(c, Goal(more, U.High2{}),
  &_: {C.second(b) == False{} : Bool} -> &_: {C.hex(b) == True{} : Bool} -> C.Said(more)):
  match c:
    case True{}:
      g
    case False{}:
      in_coded.low(U.digit.low(b), b, more, g)

# a piece's octets, before some others
def one(piece: C.Piece, m: List<&2, U32>) -> List<&2, U32>:
  match piece:
    case C.Plain{a}:
      a <> m
    case C.Escape{a}:
      92 <> a <> m
    case C.Hexed{a}:
      92 <> 117 <> a <> m
    case C.Dee{d, a}:
      92 <> 117 <> d <> a <> m
    case C.Pair{d, h, x, y, e, l}:
      92 <> 117 <> d <> h <> x <> y <> 92 <> 117 <> e <> l <> m
    case C.Duo{a, b}:
      a <> b <> m
    case C.Trio{a, b, c}:
      a <> b <> c <> m
    case C.Quad{a, b, c, d}:
      a <> b <> c <> d <> m

# it is what a first piece is rendered as
def one_rendered(
  piece: C.Piece,
  +pieces: List<&2, C.Piece>
) -> {C.render(piece <> pieces) == one(piece, C.render(pieces)) : List<&2, U32>}:
  match piece:
    case C.Plain{_}:
      {==}
    case C.Escape{_}:
      {==}
    case C.Hexed{_}:
      {==}
    case C.Dee{_, _}:
      {==}
    case C.Pair{_, _, _, _, _, _}:
      {==}
    case C.Duo{_, _}:
      {==}
    case C.Trio{_, _, _}:
      {==}
    case C.Quad{_, _, _, _}:
      {==}

# a good piece before what some pieces say
def said_one(
  +piece: C.Piece,
  +m: List<&2, U32>,
  +g: {C.good(piece) == True{} : Bool},
  s: C.Said(m)
) -> C.Said(one(piece, m)):
  (+pieces, rest) = s
  (same, all) = rest
  (piece <> pieces,
    (Equal.trans(List<&2, U32>, C.render(piece <> pieces), one(piece, C.render(pieces)), one(piece, m),
      one_rendered(piece, pieces),
      Equal.cong(List<&2, U32>, List<&2, U32>, w => one(piece, w), C.render(pieces), m, same)),
    Chars.both(C.good(piece), C.all(pieces), g, all)))

# the four facts about a first half
def Half(d: U32, h: U32, x: U32, y: U32) -> Type:
  &_: {C.dee(d) == True{} : Bool} -> &_: {C.first(h) == True{} : Bool}
    -> &_: {C.hex(x) == True{} : Bool} -> {C.hex(y) == True{} : Bool}

# a pair before its last digit
def pair.last(
  +d: U32,
  +h: U32,
  +x: U32,
  +y: U32,
  +e: U32,
  l: List<&2, U32>,
  known: &_: Half(d, h, x, y) -> {C.dee(e) == True{} : Bool},
  g: Goal(l, U.PairedD{})
) -> C.Said(92 <> 117 <> d <> h <> x <> y <> 92 <> 117 <> e <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(92 <> 117 <> d <> h <> x <> y <> 92 <> 117 <> e <> Nil{}), g)
    case Con{+b, +m}:
      (half, ge) = known
      (gd, rest) = half
      (gh, more) = rest
      (gx, gy) = more
      (gl, said) = g
      +r4 = {Bool.and(C.dee(e), C.second(b)) : Bool}
      +r3 = {Bool.and(C.hex(y), r4) : Bool}
      +r2 = {Bool.and(C.hex(x), r3) : Bool}
      +r1 = {Bool.and(C.first(h), r2) : Bool}
      said_one(C.Pair{d, h, x, y, e, b}, m,
        Chars.both(C.dee(d), r1, gd, Chars.both(C.first(h), r2, gh, Chars.both(C.hex(x), r3, gx,
          Chars.both(C.hex(y), r4, gy, Chars.both(C.dee(e), C.second(b), ge, gl))))),
        said)

# a pair before the `d` of its second half
def pair.code(
  +d: U32,
  +h: U32,
  +x: U32,
  +y: U32,
  known: Half(d, h, x, y),
  l: List<&2, U32>,
  g: Goal(l, U.PairedCode{})
) -> C.Said(92 <> 117 <> d <> h <> x <> y <> 92 <> 117 <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(92 <> 117 <> d <> h <> x <> y <> 92 <> 117 <> Nil{}), g)
    case Con{+b, +m}:
      (ge, rest) = g
      pair.last(d, h, x, y, b, m, (known, ge), rest)

# before its `u`
def pair.slash(
  +d: U32,
  +h: U32,
  +x: U32,
  +y: U32,
  known: Half(d, h, x, y),
  l: List<&2, U32>,
  g: Goal(l, U.PairedSlash{})
) -> C.Said(92 <> 117 <> d <> h <> x <> y <> 92 <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(92 <> 117 <> d <> h <> x <> y <> 92 <> Nil{}), g)
    case Con{+b, +m}:
      (same, rest) = g
      %Equal.sym(U32, b, 117, Words.equal(b, 117, same)) : C.Said(92 <> 117 <> d <> h <> x <> y <> 92 <> _ <> m)
      pair.code(d, h, x, y, known, m, rest)

# before its backslash
def pair.paired(
  +d: U32,
  +h: U32,
  +x: U32,
  +y: U32,
  known: Half(d, h, x, y),
  l: List<&2, U32>,
  g: Goal(l, U.Paired{})
) -> C.Said(92 <> 117 <> d <> h <> x <> y <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(92 <> 117 <> d <> h <> x <> y <> Nil{}), g)
    case Con{+b, +m}:
      (same, rest) = g
      %Equal.sym(U32, b, 92, Words.equal(b, 92, same)) : C.Said(92 <> 117 <> d <> h <> x <> y <> _ <> m)
      pair.slash(d, h, x, y, known, m, rest)

# before the last digit of its first half
def pair.low(
  +d: U32,
  +h: U32,
  +x: U32,
  +gx: {C.hex(x) == True{} : Bool},
  l: List<&2, U32>,
  known: &_: {C.dee(d) == True{} : Bool} -> {C.first(h) == True{} : Bool},
  g: Goal(l, U.High1{})
) -> C.Said(92 <> 117 <> d <> h <> x <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(92 <> 117 <> d <> h <> x <> Nil{}), g)
    case Con{+y, m}:
      (gd, gh) = known
      (gy, rest) = g
      pair.paired(d, h, x, y, (gd, (gh, (gx, gy))), m, rest)

# before the last two digits of its first half
def pair.high(
  +d: U32,
  +h: U32,
  known: &_: {C.dee(d) == True{} : Bool} -> {C.first(h) == True{} : Bool},
  l: List<&2, U32>,
  g: Goal(l, U.High2{})
) -> C.Said(92 <> 117 <> d <> h <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(92 <> 117 <> d <> h <> Nil{}), g)
    case Con{+x, m}:
      (gx, rest) = g
      pair.low(d, h, x, gx, m, known, rest)

# past the second digit after `\ud`
def coded.on(
  +d: U32,
  +b: U32,
  gd: {C.dee(d) == True{} : Bool},
  c: Bool,
  +e: {C.first(b) == c : Bool},
  +m: List<&2, U32>,
  g: Pick(c, Goal(m, U.High2{}), &_: {C.second(b) == False{} : Bool} -> &_: {C.hex(b) == True{} : Bool} -> C.Said(m))
) -> C.Said(92 <> 117 <> d <> b <> m):
  match c:
    case True{}:
      pair.high(d, b, (gd, e), m, g)
    case False{}:
      (ns, rest) = g
      (gh, said) = rest
      +r3 = {Bool.and(Bool.not(C.first(b)), Bool.not(C.second(b))) : Bool}
      +r2 = {Bool.and(C.hex(b), r3) : Bool}
      said_one(C.Dee{d, b}, m,
        Chars.both(C.dee(d), r2, gd, Chars.both(C.hex(b), r3, gh,
          Chars.both(Bool.not(C.first(b)), Bool.not(C.second(b)), Chars.nope(C.first(b), e),
            Chars.nope(C.second(b), ns)))),
        said)

# past `\ud`
def coded(
  +d: U32,
  gd: {C.dee(d) == True{} : Bool},
  l: List<&2, U32>,
  g: Goal(l, U.CodeD{})
) -> C.Said(92 <> 117 <> d <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(92 <> 117 <> d <> Nil{}), g)
    case Con{+b, +m}:
      coded.on(d, b, gd, C.first(b), {==}, m, g)

# past the first digit of an escape
def code.on(
  +b: U32,
  c: Bool,
  +e: {C.dee(b) == c : Bool},
  +m: List<&2, U32>,
  g: Pick(c, Goal(m, U.CodeD{}), &_: {C.hex(b) == True{} : Bool} -> C.Said(m))
) -> C.Said(92 <> 117 <> b <> m):
  match c:
    case True{}:
      coded(b, e, m, g)
    case False{}:
      (gh, said) = g
      said_one(C.Hexed{b}, m, Chars.both(C.hex(b), Bool.not(C.dee(b)), gh, Chars.nope(C.dee(b), e)), said)

# past `\u`
def code(l: List<&2, U32>, g: Goal(l, U.Code{})) -> C.Said(92 <> 117 <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(92 <> 117 <> Nil{}), g)
    case Con{+b, +m}:
      code.on(b, C.dee(b), {==}, m, g)

# past a backslash and one octet
def slash.on(
  +b: U32,
  c: Bool,
  +e: {U32.is_eq(b, 117) == c : Bool},
  +m: List<&2, U32>,
  g: Pick(c, Goal(m, U.Code{}), &_: {U32.is_lt(b, 128) == True{} : Bool} -> C.Said(m))
) -> C.Said(92 <> b <> m):
  match c:
    case True{}:
      %Equal.sym(U32, b, 117, Words.equal(b, 117, e)) : C.Said(92 <> _ <> m)
      code(m, g)
    case False{}:
      (lt, said) = g
      said_one(C.Escape{b}, m,
        Chars.both(U32.is_lt(b, 128), Bool.not(U32.is_eq(b, 117)), lt, Chars.nope(U32.is_eq(b, 117), e)), said)

# past a backslash
def slash(l: List<&2, U32>, g: Goal(l, U.Slash{})) -> C.Said(92 <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(92 <> Nil{}), g)
    case Con{+b, +m}:
      slash.on(b, U32.is_eq(b, 117), {==}, m, g)

# past an ASCII octet, by whether it is a backslash
def ascii(
  +o: U32,
  lt: {U32.is_lt(o, 128) == True{} : Bool},
  c: Bool,
  +e: {U32.is_eq(o, 92) == c : Bool},
  +m: List<&2, U32>,
  g: Goal(m, U.pick(c, U.Slash{}, U.Between{}))
) -> C.Said(o <> m):
  match c:
    case True{}:
      %Equal.sym(U32, o, 92, Words.equal(o, 92, e)) : C.Said(_ <> m)
      slash(m, g)
    case False{}:
      said_one(C.Plain{o}, m,
        Chars.both(U32.is_lt(o, 128), Bool.not(U32.is_eq(o, 92)), lt, Chars.nope(U32.is_eq(o, 92), e)),
        between(m, g))

# whether three octets' first two are right
def first3(+a: U32, +b: U32) -> Bool:
  C.either(U32.is_eq(a, 224), C.among(b, 160, 191),
    C.either(U32.is_eq(a, 237), C.among(b, 128, 159), Bool.and(C.lead3(a), C.on(b))))

# and four octets'
def first4(+a: U32, +b: U32) -> Bool:
  C.either(U32.is_eq(a, 240), C.among(b, 144, 191),
    C.either(U32.is_eq(a, 244), C.among(b, 128, 143), Bool.and(C.lead4(a), C.on(b))))

# the third octet of a character of three
def third(
  +a: U32,
  +b: U32,
  first: {first3(a, b) == True{} : Bool},
  l: List<&2, U32>,
  g: Goal(l, U.One{})
) -> C.Said(a <> b <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(a <> b <> Nil{}), g)
    case Con{+c, +m}:
      (gc, said) = g
      said_one(C.Trio{a, b, c}, m, Chars.both(first3(a, b), C.on(c), first, gc), said)

# the last of a character of four
def fourth.last(
  +a: U32,
  +b: U32,
  +c: U32,
  l: List<&2, U32>,
  known: &_: {first4(a, b) == True{} : Bool} -> {C.on(c) == True{} : Bool},
  g: Goal(l, U.One{})
) -> C.Said(a <> b <> c <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(a <> b <> c <> Nil{}), g)
    case Con{+d, +m}:
      (first, gc) = known
      (gd, said) = g
      said_one(C.Quad{a, b, c, d}, m,
        Chars.both(first4(a, b), Bool.and(C.on(c), C.on(d)), first, Chars.both(C.on(c), C.on(d), gc, gd)), said)

# the last two
def fourth(
  +a: U32,
  +b: U32,
  first: {first4(a, b) == True{} : Bool},
  l: List<&2, U32>,
  g: Goal(l, U.Two{})
) -> C.Said(a <> b <> l):
  match l:
    case Nil{}:
      Empty.absurd(C.Said(a <> b <> Nil{}), g)
    case Con{+c, m}:
      (gc, rest) = g
      fourth.last(a, b, c, m, (first, gc), rest)

# an octet below 244 is not 244
def not244(
  +a: U32,
  c: Bool,
  +e: {U32.is_eq(a, 244) == c : Bool},
  lt: {U32.is_lt(a, 244) == True{} : Bool}
) -> {U32.is_eq(a, 244) == False{} : Bool}:
  match c:
    case False{}:
      e
    case True{}:
      at = Equal.cong(U32, Bool, w => U32.is_lt(w, 244), a, 244, Words.equal(a, 244, e))
      Empty.absurd({U32.is_eq(a, 244) == False{} : Bool},
        Bools.impossible(Equal.trans(Bool, False{}, U32.is_lt(a, 244), True{},
          Equal.sym(Bool, U32.is_lt(a, 244), False{}, at), lt)))

# three octets whose first is none of E0 and ED
def general3(
  +a: U32,
  +b: U32,
  q0: {U32.is_eq(a, 224) == False{} : Bool},
  qd: {U32.is_eq(a, 237) == False{} : Bool},
  g: {Bool.and(C.lead3(a), C.on(b)) == True{} : Bool}
) -> {first3(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, 224), False{}, q0) : {C.either(_, C.among(b, 160, 191),
    C.either(U32.is_eq(a, 237), C.among(b, 128, 159), Bool.and(C.lead3(a), C.on(b)))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(a, 237), False{}, qd) :
    {C.either(_, C.among(b, 128, 159), Bool.and(C.lead3(a), C.on(b))) == True{} : Bool}
  g

# four whose first is none of F0 and F4
def general4(
  +a: U32,
  +b: U32,
  q0: {U32.is_eq(a, 240) == False{} : Bool},
  q4: {U32.is_eq(a, 244) == False{} : Bool},
  g: {Bool.and(C.lead4(a), C.on(b)) == True{} : Bool}
) -> {first4(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, 240), False{}, q0) : {C.either(_, C.among(b, 144, 191),
    C.either(U32.is_eq(a, 244), C.among(b, 128, 143), Bool.and(C.lead4(a), C.on(b)))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(a, 244), False{}, q4) :
    {C.either(_, C.among(b, 128, 143), Bool.and(C.lead4(a), C.on(b))) == True{} : Bool}
  g

# E0 and its second octet
def e0_first(
  +a: U32,
  +b: U32,
  e: {U32.is_eq(a, 224) == True{} : Bool},
  g: {C.among(b, 160, 191) == True{} : Bool}
) -> {first3(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, 224), True{}, e) : {C.either(_, C.among(b, 160, 191),
    C.either(U32.is_eq(a, 237), C.among(b, 128, 159), Bool.and(C.lead3(a), C.on(b)))) == True{} : Bool}
  g

# ED and its second
def ed_first(
  +a: U32,
  +b: U32,
  q0: {U32.is_eq(a, 224) == False{} : Bool},
  e: {U32.is_eq(a, 237) == True{} : Bool},
  g: {C.among(b, 128, 159) == True{} : Bool}
) -> {first3(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, 224), False{}, q0) : {C.either(_, C.among(b, 160, 191),
    C.either(U32.is_eq(a, 237), C.among(b, 128, 159), Bool.and(C.lead3(a), C.on(b)))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(a, 237), True{}, e) :
    {C.either(_, C.among(b, 128, 159), Bool.and(C.lead3(a), C.on(b))) == True{} : Bool}
  g

# F0 and its second
def f0_first(
  +a: U32,
  +b: U32,
  e: {U32.is_eq(a, 240) == True{} : Bool},
  g: {C.among(b, 144, 191) == True{} : Bool}
) -> {first4(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, 240), True{}, e) : {C.either(_, C.among(b, 144, 191),
    C.either(U32.is_eq(a, 244), C.among(b, 128, 143), Bool.and(C.lead4(a), C.on(b)))) == True{} : Bool}
  g

# F4 and its second
def f4_first(
  +a: U32,
  +b: U32,
  q0: {U32.is_eq(a, 240) == False{} : Bool},
  e: {U32.is_eq(a, 244) == True{} : Bool},
  g: {C.among(b, 128, 143) == True{} : Bool}
) -> {first4(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, 240), False{}, q0) : {C.either(_, C.among(b, 144, 191),
    C.either(U32.is_eq(a, 244), C.among(b, 128, 143), Bool.and(C.lead4(a), C.on(b)))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(a, 244), True{}, e) :
    {C.either(_, C.among(b, 128, 143), Bool.and(C.lead4(a), C.on(b))) == True{} : Bool}
  g

# what is known of a first octet, test after test
type F0<-a: U32> is Data:
  F0{low: {U32.is_lt(a, 128) == False{} : Bool}, on: {U32.is_lt(a, 194) == False{} : Bool}}

# and past the next test
type F1<-a: U32> is Data:
  F1{known: F0<a>, no: {U32.is_lt(a, 224) == False{} : Bool}}

# and past the next test
type F2<-a: U32> is Data:
  F2{known: F1<a>, no: {U32.is_eq(a, 224) == False{} : Bool}}

# and past the next test
type F3<-a: U32> is Data:
  F3{known: F2<a>, no: {U32.is_eq(a, 237) == False{} : Bool}}

# and past the next test
type F4<-a: U32> is Data:
  F4{known: F3<a>, no: {U32.is_lt(a, 240) == False{} : Bool}}

# and past the next test
type F5<-a: U32> is Data:
  F5{known: F4<a>, no: {U32.is_eq(a, 240) == False{} : Bool}}

# past a first octet, by its test at F4
def lead.f4(
  +a: U32,
  c: Bool,
  +e: {U32.is_eq(a, 244) == c : Bool},
  l: List<&2, U32>,
  known: F5<a>,
  g: Goal(l, U.pick(c, U.AfterF4{}, U.Bad{}))
) -> C.Said(a <> l):
  match c:
    case True{}:
      match l:
        case Nil{}:
          Empty.absurd(C.Said(a <> Nil{}), g)
        case Con{+b, +m}:
          match known:
            case F5{_, +q240}:
              (gb, rest) = g
              fourth(a, b, f4_first(a, b, q240, e, gb), m, rest)
    case False{}:
      Empty.absurd(C.Said(a <> l), never(l, g))

# past a first octet, by its test at F244
def lead.f244(
  +a: U32,
  c: Bool,
  +e: {U32.is_lt(a, 244) == c : Bool},
  l: List<&2, U32>,
  known: F5<a>,
  g: Goal(l, U.pick(c, U.Three{}, Chars.from_f4(a)))
) -> C.Said(a <> l):
  match c:
    case True{}:
      match l:
        case Nil{}:
          Empty.absurd(C.Said(a <> Nil{}), g)
        case Con{+b, +m}:
          match known:
            case F5{F4{F3{F2{F1{F0{+e128, +e194}, +e224}, +q224}, +q237}, +e240}, +q240}:
              (gb, rest) = g
              +l4 = Chars.both(Bool.not(U32.is_lt(a, 128)),
                Bool.and(Bool.not(U32.is_lt(a, 194)), Bool.and(Bool.not(U32.is_lt(a, 224)),
                Bool.and(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)),
                Bool.and(Bool.not(U32.is_lt(a, 240)), Bool.and(Bool.not(U32.is_eq(a, 240)),
                Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))))))))), Chars.nope(U32.is_lt(a, 128), e128),
              Chars.both(Bool.not(U32.is_lt(a, 194)), Bool.and(Bool.not(U32.is_lt(a, 224)),
                Bool.and(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)),
                Bool.and(Bool.not(U32.is_lt(a, 240)), Bool.and(Bool.not(U32.is_eq(a, 240)),
                Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244)))))))), Chars.nope(U32.is_lt(a, 194), e194),
              Chars.both(Bool.not(U32.is_lt(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 224)),
                Bool.and(Bool.not(U32.is_eq(a, 237)), Bool.and(Bool.not(U32.is_lt(a, 240)),
                Bool.and(Bool.not(U32.is_eq(a, 240)), Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))))))),
                Chars.nope(U32.is_lt(a, 224), e224),
              Chars.both(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)),
                Bool.and(Bool.not(U32.is_lt(a, 240)), Bool.and(Bool.not(U32.is_eq(a, 240)),
                Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244)))))), Chars.nope(U32.is_eq(a, 224), q224),
              Chars.both(Bool.not(U32.is_eq(a, 237)), Bool.and(Bool.not(U32.is_lt(a, 240)),
                Bool.and(Bool.not(U32.is_eq(a, 240)), Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))))),
                Chars.nope(U32.is_eq(a, 237), q237),
              Chars.both(Bool.not(U32.is_lt(a, 240)), Bool.and(Bool.not(U32.is_eq(a, 240)),
                Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244)))), Chars.nope(U32.is_lt(a, 240), e240),
              Chars.both(Bool.not(U32.is_eq(a, 240)), Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))),
                Chars.nope(U32.is_eq(a, 240), q240),
              Chars.both(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244)), e,
              Chars.nope(U32.is_eq(a, 244), not244(a, U32.is_eq(a, 244), {==}, e))))))))))
              fourth(a, b, general4(a, b, q240, not244(a, U32.is_eq(a, 244), {==}, e),
                Chars.both(C.lead4(a), C.on(b), l4, gb)), m, rest)
    case False{}:
      lead.f4(a, U32.is_eq(a, 244), {==}, l, known, g)

# past a first octet, by its test at F0
def lead.f0(
  +a: U32,
  c: Bool,
  +e: {U32.is_eq(a, 240) == c : Bool},
  l: List<&2, U32>,
  known: F4<a>,
  g: Goal(l, U.pick(c, U.AfterF0{}, Chars.from_244(a)))
) -> C.Said(a <> l):
  match c:
    case True{}:
      match l:
        case Nil{}:
          Empty.absurd(C.Said(a <> Nil{}), g)
        case Con{+b, +m}:
          (gb, rest) = g
          fourth(a, b, f0_first(a, b, e, gb), m, rest)
    case False{}:
      lead.f244(a, U32.is_lt(a, 244), {==}, l, F5{known, e}, g)

# past a first octet, by its test at F240
def lead.f240(
  +a: U32,
  c: Bool,
  +e: {U32.is_lt(a, 240) == c : Bool},
  l: List<&2, U32>,
  known: F3<a>,
  g: Goal(l, U.pick(c, U.Two{}, Chars.from_f0(a)))
) -> C.Said(a <> l):
  match c:
    case True{}:
      match l:
        case Nil{}:
          Empty.absurd(C.Said(a <> Nil{}), g)
        case Con{+b, +m}:
          match known:
            case F3{F2{F1{F0{+e128, +e194}, +e224}, +q224}, +q237}:
              (gb, rest) = g
              +l3 = Chars.both(Bool.not(U32.is_lt(a, 128)),
                Bool.and(Bool.not(U32.is_lt(a, 194)), Bool.and(Bool.not(U32.is_lt(a, 224)),
                Bool.and(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240))))),
                Chars.nope(U32.is_lt(a, 128), e128),
              Chars.both(Bool.not(U32.is_lt(a, 194)), Bool.and(Bool.not(U32.is_lt(a, 224)),
                Bool.and(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240)))),
                Chars.nope(U32.is_lt(a, 194), e194),
              Chars.both(Bool.not(U32.is_lt(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 224)),
                Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240))), Chars.nope(U32.is_lt(a, 224), e224),
              Chars.both(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240)),
                Chars.nope(U32.is_eq(a, 224), q224),
              Chars.both(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240), Chars.nope(U32.is_eq(a, 237), q237),
              e)))))
              third(a, b, general3(a, b, q224, q237, Chars.both(C.lead3(a), C.on(b), l3, gb)), m, rest)
    case False{}:
      lead.f0(a, U32.is_eq(a, 240), {==}, l, F4{known, e}, g)

# past a first octet, by its test at ED
def lead.ed(
  +a: U32,
  c: Bool,
  +e: {U32.is_eq(a, 237) == c : Bool},
  l: List<&2, U32>,
  known: F2<a>,
  g: Goal(l, U.pick(c, U.AfterED{}, Chars.from_240(a)))
) -> C.Said(a <> l):
  match c:
    case True{}:
      match l:
        case Nil{}:
          Empty.absurd(C.Said(a <> Nil{}), g)
        case Con{+b, +m}:
          match known:
            case F2{_, +q224}:
              (gb, rest) = g
              third(a, b, ed_first(a, b, q224, e, gb), m, rest)
    case False{}:
      lead.f240(a, U32.is_lt(a, 240), {==}, l, F3{known, e}, g)

# past a first octet, by its test at E0
def lead.e0(
  +a: U32,
  c: Bool,
  +e: {U32.is_eq(a, 224) == c : Bool},
  l: List<&2, U32>,
  known: F1<a>,
  g: Goal(l, U.pick(c, U.AfterE0{}, Chars.from_ed(a)))
) -> C.Said(a <> l):
  match c:
    case True{}:
      match l:
        case Nil{}:
          Empty.absurd(C.Said(a <> Nil{}), g)
        case Con{+b, +m}:
          (gb, rest) = g
          third(a, b, e0_first(a, b, e, gb), m, rest)
    case False{}:
      lead.ed(a, U32.is_eq(a, 237), {==}, l, F2{known, e}, g)

# past a first octet, by its test at F224
def lead.f224(
  +a: U32,
  c: Bool,
  +e: {U32.is_lt(a, 224) == c : Bool},
  l: List<&2, U32>,
  known: F0<a>,
  g: Goal(l, U.pick(c, U.One{}, Chars.from_e0(a)))
) -> C.Said(a <> l):
  match c:
    case True{}:
      match l:
        case Nil{}:
          Empty.absurd(C.Said(a <> Nil{}), g)
        case Con{+b, +m}:
          match known:
            case F0{+e128, +e194}:
              (gb, said) = g
              +l2 = Chars.both(Bool.not(U32.is_lt(a, 128)), Bool.and(Bool.not(U32.is_lt(a, 194)), U32.is_lt(a, 224)),
                Chars.nope(U32.is_lt(a, 128), e128),
              Chars.both(Bool.not(U32.is_lt(a, 194)), U32.is_lt(a, 224), Chars.nope(U32.is_lt(a, 194), e194),
              e))
              said_one(C.Duo{a, b}, m, Chars.both(C.lead2(a), C.on(b), l2, gb), said)
    case False{}:
      lead.e0(a, U32.is_eq(a, 224), {==}, l, F1{known, e}, g)

# past a first octet that is no ASCII, by whether it only goes on
def lead.f194(
  +a: U32,
  c: Bool,
  +e: {U32.is_lt(a, 194) == c : Bool},
  l: List<&2, U32>,
  known: {U32.is_lt(a, 128) == False{} : Bool},
  g: Goal(l, U.pick(c, U.Bad{}, Chars.from_224(a)))
) -> C.Said(a <> l):
  match c:
    case True{}:
      Empty.absurd(C.Said(a <> l), never(l, g))
    case False{}:
      lead.f224(a, U32.is_lt(a, 224), {==}, l, F0{known, e}, g)

# past a first octet, by whether it is ASCII
def start(
  +o: U32,
  c: Bool,
  +e: {U32.is_lt(o, 128) == c : Bool},
  +m: List<&2, U32>,
  g: Goal(m, U.lead.on(c, o))
) -> C.Said(o <> m):
  match c:
    case True{}:
      ascii(o, e, U32.is_eq(o, 92), {==}, m, g)
    case False{}:
      lead.f194(o, U32.is_lt(o, 194), {==}, m, e, g)

# what must follow before an octet, from what must after it
def build(s: U.State, +o: U32, +m: List<&2, U32>, g: Goal(m, U.step(s, o))) -> Goal(o <> m, s):
  match s:
    case U.Between{}:
      start(o, U32.is_lt(o, 128), {==}, m, g)
    case U.One{}:
      in_one(o, m, g)
    case U.Two{}:
      in_two(o, m, g)
    case U.Three{}:
      in_three(o, m, g)
    case U.AfterE0{}:
      in_aftere0(o, m, g)
    case U.AfterED{}:
      in_aftered(o, m, g)
    case U.AfterF0{}:
      in_afterf0(o, m, g)
    case U.AfterF4{}:
      in_afterf4(o, m, g)
    case U.Slash{}:
      in_slash.on(U32.is_eq(o, 117), o, m, g)
    case U.Code{}:
      in_code.on(C.dee(o), o, m, g)
    case U.CodeD{}:
      in_coded.on(C.first(o), o, m, g)
    case U.High2{}:
      in_high2(o, m, g)
    case U.High1{}:
      in_high1(o, m, g)
    case U.Paired{}:
      in_paired(o, m, g)
    case U.PairedSlash{}:
      in_pairedslash(o, m, g)
    case U.PairedCode{}:
      in_pairedcode(o, m, g)
    case U.PairedD{}:
      in_pairedd(o, m, g)
    case U.Bad{}:
      never(m, g)

# nothing but a reading between characters may end
def ended(s: U.State, h: {U.done(s) == True{} : Bool}) -> Goal(Nil{}, s):
  match s:
    case U.Between{}:
      (Nil{}, ({==}, {==}))
    case U.One{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.Two{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.Three{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.AfterE0{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.AfterED{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.AfterF0{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.AfterF4{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.Slash{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.Code{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.CodeD{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.High2{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.High1{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.Paired{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.PairedSlash{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.PairedCode{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.PairedD{}:
      Empty.absurd(Empty, Bools.impossible(h))
    case U.Bad{}:
      Empty.absurd(Empty, Bools.impossible(h))

# a reading that ends between characters had all that must follow
def spoken(l: List<&2, U32>, +s: U.State, h: {U.done(U.run(l, s)) == True{} : Bool}) -> Goal(l, s):
  match l:
    case Nil{}:
      ended(s, h)
    case Con{+o, +m}:
      build(s, o, m, spoken(m, U.step(s, o), h))
