# that the octets `Unicode.holds` takes are exactly what some good pieces say
import Base
import 0xb8685a1199becb25163d4313eaae360a/src/facts/bools.bend as Bools
import ../../laws/defs/Characters.bend as C
import ../../src/unicode.bend as U
import ./Words.bend as Words

# both halves of a true conjunction
def both(a: Bool, b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} _:
      Empty.absurd({Bool.and(False{}, b) == True{} : Bool}, Bools.impossible(ea))
    case True{} False{}:
      Empty.absurd({Bool.and(True{}, False{}) == True{} : Bool}, Bools.impossible(eb))

# the first half of one
def fst(a: Bool, b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

# and the second
def snd(a: Bool, b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      Empty.absurd({b == True{} : Bool}, Bools.impossible(e))

# what isn't so is false
def none(a: Bool, e: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(e))

# what is false isn't so
def nope(a: Bool, e: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  %Equal.sym(Bool, a, False{}, e) : {Bool.not(_) == True{} : Bool}
  {==}

# a choice between states whose condition holds
def yes(c: Bool, x: U.State, y: U.State, e: {c == True{} : Bool}) -> {U.pick(c, x, y) == x : U.State}:
  %Equal.sym(Bool, c, True{}, e) : {U.pick(_, x, y) == x : U.State}
  {==}

# and whose doesn't
def no(c: Bool, x: U.State, y: U.State, e: {c == False{} : Bool}) -> {U.pick(c, x, y) == y : U.State}:
  %Equal.sym(Bool, c, False{}, e) : {U.pick(_, x, y) == y : U.State}
  {==}

# one octet on, then the rest
def move(
  +s: U.State,
  +o: U32,
  +t: U.State,
  +more: List<&2, U32>,
  +e: {U.step(s, o) == t : U.State},
  h: {U.done(U.run(more, t)) == True{} : Bool}
) -> {U.done(U.run(o <> more, s)) == True{} : Bool}:
  %Equal.sym(U.State, U.step(s, o), t, e) : {U.done(U.run(more, _)) == True{} : Bool}
  h

# `lead.high` from its test of f4 on
def from_f4(+a: U32) -> U.State:
  U.pick(U32.is_eq(a, 244), U.AfterF4{}, U.Bad{})

# `lead.high` from its test of 244 on
def from_244(+a: U32) -> U.State:
  U.pick(U32.is_lt(a, 244), U.Three{}, from_f4(a))

# `lead.high` from its test of f0 on
def from_f0(+a: U32) -> U.State:
  U.pick(U32.is_eq(a, 240), U.AfterF0{}, from_244(a))

# `lead.high` from its test of 240 on
def from_240(+a: U32) -> U.State:
  U.pick(U32.is_lt(a, 240), U.Two{}, from_f0(a))

# `lead.high` from its test of ed on
def from_ed(+a: U32) -> U.State:
  U.pick(U32.is_eq(a, 237), U.AfterED{}, from_240(a))

# `lead.high` from its test of e0 on
def from_e0(+a: U32) -> U.State:
  U.pick(U32.is_eq(a, 224), U.AfterE0{}, from_ed(a))

# `lead.high` from its test of 224 on
def from_224(+a: U32) -> U.State:
  U.pick(U32.is_lt(a, 224), U.One{}, from_e0(a))

# the facts that an octet is past ASCII and past what only goes on
def High(a: U32) -> Type:
  &_: {U32.is_lt(a, 128) == False{} : Bool} -> {U32.is_lt(a, 194) == False{} : Bool}

# such an octet is read by the tests from 224 on
def past194(+a: U32, known: High(a)) -> {U.lead(a) == from_224(a) : U.State}:
  (e1, e2) = known
  Equal.trans(U.State, U.lead(a), U.lead.high(a), from_224(a),
    Equal.cong(Bool, U.State, x => U.lead.on(x, a), U32.is_lt(a, 128), False{}, e1),
    no(U32.is_lt(a, 194), U.Bad{}, from_224(a), e2))

# one past 224, by the tests from E0 on
def past224(+a: U32, known: High(a), e: {U32.is_lt(a, 224) == False{} : Bool}) -> {U.lead(a) == from_e0(a) : U.State}:
  Equal.trans(U.State, U.lead(a), from_224(a), from_e0(a), past194(a, known),
    no(U32.is_lt(a, 224), U.One{}, from_e0(a), e))

# a duo is two octets of a character
def duo(
  +a: U32,
  +b: U32,
  +more: List<&2, U32>,
  +g: {C.good(C.Duo{a, b}) == True{} : Bool},
  h: {U.done(U.run(more, U.Between{})) == True{} : Bool}
) -> {U.done(U.run(a <> b <> more, U.Between{})) == True{} : Bool}:
  +g1 = fst(C.lead2(a), C.on(b), g)
  +gb = snd(C.lead2(a), C.on(b), g)
  +g2 = snd(Bool.not(U32.is_lt(a, 128)), Bool.and(Bool.not(U32.is_lt(a, 194)), U32.is_lt(a, 224)), g1)
  +e1 = none(U32.is_lt(a, 128), fst(Bool.not(U32.is_lt(a, 128)),
    Bool.and(Bool.not(U32.is_lt(a, 194)), U32.is_lt(a, 224)), g1))
  +e2 = none(U32.is_lt(a, 194), fst(Bool.not(U32.is_lt(a, 194)), U32.is_lt(a, 224), g2))
  +e3 = snd(Bool.not(U32.is_lt(a, 194)), U32.is_lt(a, 224), g2)
  move(U.Between{}, a, U.One{}, b <> more,
    Equal.trans(U.State, U.lead(a), from_224(a), U.One{}, past194(a, (e1, e2)),
      yes(U32.is_lt(a, 224), U.One{}, from_e0(a), e3)),
    move(U.One{}, b, U.Between{}, more, yes(U.within(b, 128, 191), U.Between{}, U.Bad{}, gb), h))

# an octet that lead3 says starts three is read so
def lead3_read(+a: U32, +g: {C.lead3(a) == True{} : Bool}) -> {U.lead(a) == U.Two{} : U.State}:
  +k0 = fst(Bool.not(U32.is_lt(a, 128)), Bool.and(Bool.not(U32.is_lt(a, 194)),
    Bool.and(Bool.not(U32.is_lt(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240))))), g)
  +r0 = snd(Bool.not(U32.is_lt(a, 128)), Bool.and(Bool.not(U32.is_lt(a, 194)),
    Bool.and(Bool.not(U32.is_lt(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240))))), g)
  +k1 = fst(Bool.not(U32.is_lt(a, 194)), Bool.and(Bool.not(U32.is_lt(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240)))), r0)
  +r1 = snd(Bool.not(U32.is_lt(a, 194)), Bool.and(Bool.not(U32.is_lt(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240)))), r0)
  +k2 = fst(Bool.not(U32.is_lt(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240))), r1)
  +r2 = snd(Bool.not(U32.is_lt(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240))), r1)
  +k3 = fst(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240)), r2)
  +r3 = snd(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240)), r2)
  +k4 = fst(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240), r3)
  +r4 = snd(Bool.not(U32.is_eq(a, 237)), U32.is_lt(a, 240), r3)
  +to_e0 = past224(a, (none(U32.is_lt(a, 128), k0), none(U32.is_lt(a, 194), k1)), none(U32.is_lt(a, 224), k2))
  +s0 = Equal.trans(U.State, U.lead(a), from_e0(a), from_ed(a), to_e0,
    no(U32.is_eq(a, 224), U.AfterE0{}, from_ed(a), none(U32.is_eq(a, 224), k3)))
  +s1 = Equal.trans(U.State, U.lead(a), from_ed(a), from_240(a), s0,
    no(U32.is_eq(a, 237), U.AfterED{}, from_240(a), none(U32.is_eq(a, 237), k4)))
  Equal.trans(U.State, U.lead(a), from_240(a), U.Two{}, s1,
    yes(U32.is_lt(a, 240), U.Two{}, from_f0(a), r4))

# an octet that lead4 says starts four is read so
def lead4_read(+a: U32, +g: {C.lead4(a) == True{} : Bool}) -> {U.lead(a) == U.Three{} : U.State}:
  +k0 = fst(Bool.not(U32.is_lt(a, 128)), Bool.and(Bool.not(U32.is_lt(a, 194)),
    Bool.and(Bool.not(U32.is_lt(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 237)), Bool.and(Bool.not(U32.is_lt(a, 240)),
    Bool.and(Bool.not(U32.is_eq(a, 240)), Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))))))))), g)
  +r0 = snd(Bool.not(U32.is_lt(a, 128)), Bool.and(Bool.not(U32.is_lt(a, 194)),
    Bool.and(Bool.not(U32.is_lt(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 237)), Bool.and(Bool.not(U32.is_lt(a, 240)),
    Bool.and(Bool.not(U32.is_eq(a, 240)), Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))))))))), g)
  +k1 = fst(Bool.not(U32.is_lt(a, 194)), Bool.and(Bool.not(U32.is_lt(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)),
    Bool.and(Bool.not(U32.is_lt(a, 240)), Bool.and(Bool.not(U32.is_eq(a, 240)),
    Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244)))))))), r0)
  +r1 = snd(Bool.not(U32.is_lt(a, 194)), Bool.and(Bool.not(U32.is_lt(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)),
    Bool.and(Bool.not(U32.is_lt(a, 240)), Bool.and(Bool.not(U32.is_eq(a, 240)),
    Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244)))))))), r0)
  +k2 = fst(Bool.not(U32.is_lt(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 237)), Bool.and(Bool.not(U32.is_lt(a, 240)),
    Bool.and(Bool.not(U32.is_eq(a, 240)), Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))))))), r1)
  +r2 = snd(Bool.not(U32.is_lt(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 224)),
    Bool.and(Bool.not(U32.is_eq(a, 237)), Bool.and(Bool.not(U32.is_lt(a, 240)),
    Bool.and(Bool.not(U32.is_eq(a, 240)), Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))))))), r1)
  +k3 = fst(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)),
    Bool.and(Bool.not(U32.is_lt(a, 240)), Bool.and(Bool.not(U32.is_eq(a, 240)),
    Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244)))))), r2)
  +r3 = snd(Bool.not(U32.is_eq(a, 224)), Bool.and(Bool.not(U32.is_eq(a, 237)),
    Bool.and(Bool.not(U32.is_lt(a, 240)), Bool.and(Bool.not(U32.is_eq(a, 240)),
    Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244)))))), r2)
  +k4 = fst(Bool.not(U32.is_eq(a, 237)), Bool.and(Bool.not(U32.is_lt(a, 240)),
    Bool.and(Bool.not(U32.is_eq(a, 240)), Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))))), r3)
  +r4 = snd(Bool.not(U32.is_eq(a, 237)), Bool.and(Bool.not(U32.is_lt(a, 240)),
    Bool.and(Bool.not(U32.is_eq(a, 240)), Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))))), r3)
  +k5 = fst(Bool.not(U32.is_lt(a, 240)), Bool.and(Bool.not(U32.is_eq(a, 240)),
    Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244)))), r4)
  +r5 = snd(Bool.not(U32.is_lt(a, 240)), Bool.and(Bool.not(U32.is_eq(a, 240)),
    Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244)))), r4)
  +k6 = fst(Bool.not(U32.is_eq(a, 240)), Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))), r5)
  +r6 = snd(Bool.not(U32.is_eq(a, 240)), Bool.and(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244))), r5)
  +k7 = fst(U32.is_lt(a, 244), Bool.not(U32.is_eq(a, 244)), r6)
  +to_e0 = past224(a, (none(U32.is_lt(a, 128), k0), none(U32.is_lt(a, 194), k1)), none(U32.is_lt(a, 224), k2))
  +s0 = Equal.trans(U.State, U.lead(a), from_e0(a), from_ed(a), to_e0,
    no(U32.is_eq(a, 224), U.AfterE0{}, from_ed(a), none(U32.is_eq(a, 224), k3)))
  +s1 = Equal.trans(U.State, U.lead(a), from_ed(a), from_240(a), s0,
    no(U32.is_eq(a, 237), U.AfterED{}, from_240(a), none(U32.is_eq(a, 237), k4)))
  +s2 = Equal.trans(U.State, U.lead(a), from_240(a), from_f0(a), s1,
    no(U32.is_lt(a, 240), U.Two{}, from_f0(a), none(U32.is_lt(a, 240), k5)))
  +s3 = Equal.trans(U.State, U.lead(a), from_f0(a), from_244(a), s2,
    no(U32.is_eq(a, 240), U.AfterF0{}, from_244(a), none(U32.is_eq(a, 240), k6)))
  Equal.trans(U.State, U.lead(a), from_244(a), U.Three{}, s3,
    yes(U32.is_lt(a, 244), U.Three{}, from_f4(a), k7))

# three octets whose first is E0, or isn't and is ED, or is neither
def trio.on(
  +a: U32,
  +b: U32,
  +c: U32,
  +more: List<&2, U32>,
  +s: U.State,
  +e: {U.lead(a) == s : U.State},
  eb: {U.step(s, b) == U.One{} : U.State},
  h: {U.done(U.run(c <> more, U.One{})) == True{} : Bool}
) -> {U.done(U.run(a <> b <> c <> more, U.Between{})) == True{} : Bool}:
  move(U.Between{}, a, s, b <> c <> more, e, move(s, b, U.One{}, c <> more, eb, h))

# what a trio's first two octets must be, if the first is not E0
def ed_or(+a: U32, +b: U32) -> Bool:
  C.either(U32.is_eq(a, 237), C.among(b, 128, 159), Bool.and(C.lead3(a), C.on(b)))

# and a quad's, if it is not F0
def f4_or(+a: U32, +b: U32) -> Bool:
  C.either(U32.is_eq(a, 244), C.among(b, 128, 143), Bool.and(C.lead4(a), C.on(b)))

# what a trio's first two octets must be
def first3(+a: U32, +b: U32) -> Bool:
  C.either(U32.is_eq(a, 224), C.among(b, 160, 191),
    C.either(U32.is_eq(a, 237), C.among(b, 128, 159), Bool.and(C.lead3(a), C.on(b))))

# and a quad's
def first4(+a: U32, +b: U32) -> Bool:
  C.either(U32.is_eq(a, 240), C.among(b, 144, 191),
    C.either(U32.is_eq(a, 244), C.among(b, 128, 143), Bool.and(C.lead4(a), C.on(b))))

# by whether the first is ED
def trio.ed(
  +a: U32,
  +b: U32,
  +c: U32,
  +more: List<&2, U32>,
  ed: Bool,
  +e: {U32.is_eq(a, 237) == ed : Bool},
  +g: {C.either(ed, C.among(b, 128, 159), Bool.and(C.lead3(a), C.on(b))) == True{} : Bool},
  h: {U.done(U.run(c <> more, U.One{})) == True{} : Bool}
) -> {U.done(U.run(a <> b <> c <> more, U.Between{})) == True{} : Bool}:
  match ed:
    case True{}:
      trio.on(a, b, c, more, U.AfterED{},
        Equal.cong(U32, U.State, x => U.lead(x), a, 237, Words.equal(a, 237, e)),
        yes(U.within(b, 128, 159), U.One{}, U.Bad{}, g), h)
    case False{}:
      trio.on(a, b, c, more, U.Two{}, lead3_read(a, fst(C.lead3(a), C.on(b), g)),
        yes(U.within(b, 128, 191), U.One{}, U.Bad{}, snd(C.lead3(a), C.on(b), g)), h)

# by whether it is E0
def trio.e0(
  +a: U32,
  +b: U32,
  +c: U32,
  +more: List<&2, U32>,
  e0: Bool,
  +e: {U32.is_eq(a, 224) == e0 : Bool},
  +g: {C.either(e0, C.among(b, 160, 191), ed_or(a, b)) == True{} : Bool},
  h: {U.done(U.run(c <> more, U.One{})) == True{} : Bool}
) -> {U.done(U.run(a <> b <> c <> more, U.Between{})) == True{} : Bool}:
  match e0:
    case True{}:
      trio.on(a, b, c, more, U.AfterE0{},
        Equal.cong(U32, U.State, x => U.lead(x), a, 224, Words.equal(a, 224, e)),
        yes(U.within(b, 160, 191), U.One{}, U.Bad{}, g), h)
    case False{}:
      trio.ed(a, b, c, more, U32.is_eq(a, 237), {==}, g, h)

# a trio is three octets of a character
def trio(
  +a: U32,
  +b: U32,
  +c: U32,
  +more: List<&2, U32>,
  +g: {C.good(C.Trio{a, b, c}) == True{} : Bool},
  h: {U.done(U.run(more, U.Between{})) == True{} : Bool}
) -> {U.done(U.run(a <> b <> c <> more, U.Between{})) == True{} : Bool}:
  +first = {C.either(U32.is_eq(a, 224), C.among(b, 160, 191),
    C.either(U32.is_eq(a, 237), C.among(b, 128, 159), Bool.and(C.lead3(a), C.on(b)))) : Bool}
  trio.e0(a, b, c, more, U32.is_eq(a, 224), {==}, fst(first, C.on(c), g),
    move(U.One{}, c, U.Between{}, more, yes(U.within(c, 128, 191), U.Between{}, U.Bad{}, snd(first, C.on(c), g)), h))

# four octets after their second
def quad.on(
  +a: U32,
  +b: U32,
  +tail: List<&2, U32>,
  +s: U.State,
  +e: {U.lead(a) == s : U.State},
  eb: {U.step(s, b) == U.Two{} : U.State},
  h: {U.done(U.run(tail, U.Two{})) == True{} : Bool}
) -> {U.done(U.run(a <> b <> tail, U.Between{})) == True{} : Bool}:
  move(U.Between{}, a, s, b <> tail, e, move(s, b, U.Two{}, tail, eb, h))

# by whether the first is F4
def quad.f4(
  +a: U32,
  +b: U32,
  +tail: List<&2, U32>,
  f4: Bool,
  +e: {U32.is_eq(a, 244) == f4 : Bool},
  +g: {C.either(f4, C.among(b, 128, 143), Bool.and(C.lead4(a), C.on(b))) == True{} : Bool},
  h: {U.done(U.run(tail, U.Two{})) == True{} : Bool}
) -> {U.done(U.run(a <> b <> tail, U.Between{})) == True{} : Bool}:
  match f4:
    case True{}:
      quad.on(a, b, tail, U.AfterF4{},
        Equal.cong(U32, U.State, x => U.lead(x), a, 244, Words.equal(a, 244, e)),
        yes(U.within(b, 128, 143), U.Two{}, U.Bad{}, g), h)
    case False{}:
      quad.on(a, b, tail, U.Three{}, lead4_read(a, fst(C.lead4(a), C.on(b), g)),
        yes(U.within(b, 128, 191), U.Two{}, U.Bad{}, snd(C.lead4(a), C.on(b), g)), h)

# by whether it is F0
def quad.f0(
  +a: U32,
  +b: U32,
  +tail: List<&2, U32>,
  f0: Bool,
  +e: {U32.is_eq(a, 240) == f0 : Bool},
  +g: {C.either(f0, C.among(b, 144, 191), f4_or(a, b)) == True{} : Bool},
  h: {U.done(U.run(tail, U.Two{})) == True{} : Bool}
) -> {U.done(U.run(a <> b <> tail, U.Between{})) == True{} : Bool}:
  match f0:
    case True{}:
      quad.on(a, b, tail, U.AfterF0{},
        Equal.cong(U32, U.State, x => U.lead(x), a, 240, Words.equal(a, 240, e)),
        yes(U.within(b, 144, 191), U.Two{}, U.Bad{}, g), h)
    case False{}:
      quad.f4(a, b, tail, U32.is_eq(a, 244), {==}, g, h)

# a quad is four octets of a character
def quad(
  +a: U32,
  +b: U32,
  +c: U32,
  +d: U32,
  +more: List<&2, U32>,
  +g: {C.good(C.Quad{a, b, c, d}) == True{} : Bool},
  h: {U.done(U.run(more, U.Between{})) == True{} : Bool}
) -> {U.done(U.run(a <> b <> c <> d <> more, U.Between{})) == True{} : Bool}:
  +first = {C.either(U32.is_eq(a, 240), C.among(b, 144, 191),
    C.either(U32.is_eq(a, 244), C.among(b, 128, 143), Bool.and(C.lead4(a), C.on(b)))) : Bool}
  +last = {Bool.and(C.on(c), C.on(d)) : Bool}
  +rest = snd(first, last, g)
  quad.f0(a, b, c <> d <> more, U32.is_eq(a, 240), {==}, fst(first, last, g),
    move(U.Two{}, c, U.One{}, d <> more, yes(U.within(c, 128, 191), U.One{}, U.Bad{}, fst(C.on(c), C.on(d), rest)),
      move(U.One{}, d, U.Between{}, more, yes(U.within(d, 128, 191), U.Between{}, U.Bad{}, snd(C.on(c), C.on(d), rest)),
        h)))

# an ASCII octet that is no backslash leaves a reading between characters
def plain(
  +a: U32,
  +more: List<&2, U32>,
  +g: {C.good(C.Plain{a}) == True{} : Bool},
  h: {U.done(U.run(more, U.Between{})) == True{} : Bool}
) -> {U.done(U.run(a <> more, U.Between{})) == True{} : Bool}:
  +e1 = fst(U32.is_lt(a, 128), Bool.not(U32.is_eq(a, 92)), g)
  +e2 = none(U32.is_eq(a, 92), snd(U32.is_lt(a, 128), Bool.not(U32.is_eq(a, 92)), g))
  move(U.Between{}, a, U.Between{}, more,
    Equal.trans(U.State, U.lead(a), U.pick(U32.is_eq(a, 92), U.Slash{}, U.Between{}), U.Between{},
      Equal.cong(Bool, U.State, x => U.lead.on(x, a), U32.is_lt(a, 128), True{}, e1),
      no(U32.is_eq(a, 92), U.Slash{}, U.Between{}, e2)),
    h)

# nor does an escape of one octet
def escape(
  +a: U32,
  +more: List<&2, U32>,
  +g: {C.good(C.Escape{a}) == True{} : Bool},
  h: {U.done(U.run(more, U.Between{})) == True{} : Bool}
) -> {U.done(U.run(92 <> a <> more, U.Between{})) == True{} : Bool}:
  +e1 = fst(U32.is_lt(a, 128), Bool.not(U32.is_eq(a, 117)), g)
  +e2 = none(U32.is_eq(a, 117), snd(U32.is_lt(a, 128), Bool.not(U32.is_eq(a, 117)), g))
  move(U.Slash{}, a, U.Between{}, more,
    Equal.trans(U.State, U.step(U.Slash{}, a), U.pick(U32.is_lt(a, 128), U.Between{}, U.Bad{}), U.Between{},
      no(U32.is_eq(a, 117), U.Code{}, U.pick(U32.is_lt(a, 128), U.Between{}, U.Bad{}), e2),
      yes(U32.is_lt(a, 128), U.Between{}, U.Bad{}, e1)),
    h)

# nor `\u` and a first digit that is no `d`
def hexed(
  +a: U32,
  +more: List<&2, U32>,
  +g: {C.good(C.Hexed{a}) == True{} : Bool},
  h: {U.done(U.run(more, U.Between{})) == True{} : Bool}
) -> {U.done(U.run(92 <> 117 <> a <> more, U.Between{})) == True{} : Bool}:
  +e1 = fst(C.hex(a), Bool.not(C.dee(a)), g)
  +e2 = none(C.dee(a), snd(C.hex(a), Bool.not(C.dee(a)), g))
  move(U.Code{}, a, U.Between{}, more,
    Equal.trans(U.State, U.step(U.Code{}, a), U.pick(U.hex(a), U.Between{}, U.Bad{}), U.Between{},
      no(U.digit.d(a), U.CodeD{}, U.pick(U.hex(a), U.Between{}, U.Bad{}), e2),
      yes(U.hex(a), U.Between{}, U.Bad{}, e1)),
    h)

# nor `\ud` and a second digit below 8
def dee(
  +d: U32,
  +a: U32,
  +more: List<&2, U32>,
  +g: {C.good(C.Dee{d, a}) == True{} : Bool},
  h: {U.done(U.run(more, U.Between{})) == True{} : Bool}
) -> {U.done(U.run(92 <> 117 <> d <> a <> more, U.Between{})) == True{} : Bool}:
  +rest = {Bool.and(C.hex(a), Bool.and(Bool.not(C.first(a)), Bool.not(C.second(a)))) : Bool}
  +neither = {Bool.and(Bool.not(C.first(a)), Bool.not(C.second(a))) : Bool}
  +gd = fst(C.dee(d), rest, g)
  +g1 = snd(C.dee(d), rest, g)
  +ga = fst(C.hex(a), neither, g1)
  +g2 = snd(C.hex(a), neither, g1)
  +e1 = none(C.first(a), fst(Bool.not(C.first(a)), Bool.not(C.second(a)), g2))
  +e2 = none(C.second(a), snd(Bool.not(C.first(a)), Bool.not(C.second(a)), g2))
  +low = {U.pick(U.hex(a), U.Between{}, U.Bad{}) : U.State}
  move(U.Code{}, d, U.CodeD{}, a <> more,
    yes(U.digit.d(d), U.CodeD{}, U.pick(U.hex(d), U.Between{}, U.Bad{}), gd),
    move(U.CodeD{}, a, U.Between{}, more,
      Equal.trans(U.State, U.step(U.CodeD{}, a), U.pick(U.digit.low(a), U.Bad{}, low), U.Between{},
        no(U.digit.high(a), U.High2{}, U.pick(U.digit.low(a), U.Bad{}, low), e1),
        Equal.trans(U.State, U.pick(U.digit.low(a), U.Bad{}, low), low, U.Between{},
          no(U.digit.low(a), U.Bad{}, low, e2), yes(U.hex(a), U.Between{}, U.Bad{}, ga))),
      h))

# the second half of a pair
def half(
  +e: U32,
  +l: U32,
  +more: List<&2, U32>,
  ge: {C.dee(e) == True{} : Bool},
  gl: {C.second(l) == True{} : Bool},
  h: {U.done(U.run(more, U.Between{})) == True{} : Bool}
) -> {U.done(U.run(92 <> 117 <> e <> l <> more, U.Paired{})) == True{} : Bool}:
  move(U.PairedCode{}, e, U.PairedD{}, l <> more, yes(U.digit.d(e), U.PairedD{}, U.Bad{}, ge),
    move(U.PairedD{}, l, U.Between{}, more, yes(U.digit.low(l), U.Between{}, U.Bad{}, gl), h))

# nor a surrogate pair
def pair(
  +d: U32,
  +a: U32,
  +x: U32,
  +y: U32,
  +e: U32,
  +l: U32,
  +more: List<&2, U32>,
  rest: {C.good(C.Pair{d, a, x, y, e, l}) == True{} : Bool} & {U.done(U.run(more, U.Between{})) == True{} : Bool}
) -> {U.done(U.run(92 <> 117 <> d <> a <> x <> y <> 92 <> 117 <> e <> l <> more, U.Between{})) == True{} : Bool}:
  (+g, h) = rest
  +r4 = {Bool.and(C.dee(e), C.second(l)) : Bool}
  +r3 = {Bool.and(C.hex(y), r4) : Bool}
  +r2 = {Bool.and(C.hex(x), r3) : Bool}
  +r1 = {Bool.and(C.first(a), r2) : Bool}
  +gd = fst(C.dee(d), r1, g)
  +g1 = snd(C.dee(d), r1, g)
  +ga = fst(C.first(a), r2, g1)
  +g2 = snd(C.first(a), r2, g1)
  +gx = fst(C.hex(x), r3, g2)
  +g3 = snd(C.hex(x), r3, g2)
  +gy = fst(C.hex(y), r4, g3)
  +g4 = snd(C.hex(y), r4, g3)
  +tail = half(e, l, more, fst(C.dee(e), C.second(l), g4), snd(C.dee(e), C.second(l), g4), h)
  move(U.Code{}, d, U.CodeD{}, a <> x <> y <> 92 <> 117 <> e <> l <> more,
    yes(U.digit.d(d), U.CodeD{}, U.pick(U.hex(d), U.Between{}, U.Bad{}), gd),
    move(U.CodeD{}, a, U.High2{}, x <> y <> 92 <> 117 <> e <> l <> more,
      yes(U.digit.high(a), U.High2{},
        U.pick(U.digit.low(a), U.Bad{}, U.pick(U.hex(a), U.Between{}, U.Bad{})), ga),
      move(U.High2{}, x, U.High1{}, y <> 92 <> 117 <> e <> l <> more, yes(U.hex(x), U.High1{}, U.Bad{}, gx),
        move(U.High1{}, y, U.Paired{}, 92 <> 117 <> e <> l <> more, yes(U.hex(y), U.Paired{}, U.Bad{}, gy),
          tail))))

# the octets of good pieces are taken
def accepted(
  pieces: List<&2, C.Piece>,
  +g: {C.all(pieces) == True{} : Bool}
) -> {U.done(U.run(C.render(pieces), U.Between{})) == True{} : Bool}:
  match pieces:
    case Nil{}:
      {==}
    case Con{C.Plain{+a}, +more}:
      plain(a, C.render(more), fst(C.good(C.Plain{a}), C.all(more), g),
        accepted(more, snd(C.good(C.Plain{a}), C.all(more), g)))
    case Con{C.Escape{+a}, +more}:
      escape(a, C.render(more), fst(C.good(C.Escape{a}), C.all(more), g),
        accepted(more, snd(C.good(C.Escape{a}), C.all(more), g)))
    case Con{C.Hexed{+a}, +more}:
      hexed(a, C.render(more), fst(C.good(C.Hexed{a}), C.all(more), g),
        accepted(more, snd(C.good(C.Hexed{a}), C.all(more), g)))
    case Con{C.Dee{+d, +a}, +more}:
      dee(d, a, C.render(more), fst(C.good(C.Dee{d, a}), C.all(more), g),
        accepted(more, snd(C.good(C.Dee{d, a}), C.all(more), g)))
    case Con{C.Duo{+a, +b}, +more}:
      duo(a, b, C.render(more), fst(C.good(C.Duo{a, b}), C.all(more), g),
        accepted(more, snd(C.good(C.Duo{a, b}), C.all(more), g)))
    case Con{C.Trio{+a, +b, +c}, +more}:
      trio(a, b, c, C.render(more), fst(C.good(C.Trio{a, b, c}), C.all(more), g),
        accepted(more, snd(C.good(C.Trio{a, b, c}), C.all(more), g)))
    case Con{C.Quad{+a, +b, +c, +d}, +more}:
      quad(a, b, c, d, C.render(more), fst(C.good(C.Quad{a, b, c, d}), C.all(more), g),
        accepted(more, snd(C.good(C.Quad{a, b, c, d}), C.all(more), g)))
    case Con{C.Pair{+d, +h, +x, +y, +e, +l}, +more}:
      pair(d, h, x, y, e, l, C.render(more), (fst(C.good(C.Pair{d, h, x, y, e, l}), C.all(more), g),
        accepted(more, snd(C.good(C.Pair{d, h, x, y, e, l}), C.all(more), g))))
