# The walk's blanks and tokens against ezjson's reader: a cursor of the walk is
# a place in an array of words, and the reader over the text of the octets from
# that place goes on as the walk does.
import Base
import ezjson@1.13.0.0/src/lex.bend as Lex
import ezjson@1.13.0.0/src/octets.bend as Octets
import ezjson@1.13.0.0/src/parse.bend as Parse
import ezjson@1.13.0.0/src/read.bend as Read
import ezjson@1.13.0.0/src/utf8.bend as Utf8
import ezjson@1.13.0.0/src/value.bend as V
import ../../walk.bend as Walk
import ../../facts/text.bend as Text
import ../../facts/bools.bend as Bools
import ezjson@1.13.0.0/src/facts/octets.bend as Facts
import ezjson@1.13.0.0/src/facts/octets/held.bend as Held

# --- places ---

# the octets from a place
def view(+tree: Held.Tree, left: Nat, +at: U32) -> List<&2, U32>:  # noqa: L001 only proofs read it
  Held.octets(tree, left, at)

# what the walk sees at a place: nothing past the end
def seen.at(tree: Held.Tree, left: Nat, at: U32) -> U32:
  match left:
    case 0n:
      0
    case 1n+_:
      Held.octet(tree, at)

# what the reader comes to over some octets, between characters
def over(rd: Read.Read, octets: List<&2, U32>) -> Maybe<&2, V.Json>:  # noqa: L001 only proofs read it
  Read.run(Utf8.text.go(octets, Utf8.Whole{}), rd)

# an octet under 128 is one character to the reader
law over_ascii:
  for +rd: Read.Read
  for +octet: U32
  for +rest: List<&2, U32>
  for low: {U32.is_lt(octet, 128) == True{} : Bool}
  {over(rd, octet <> rest) == over(Read.feed(Chr{octet}, rd), rest) : Maybe<&2, V.Json>}

# by Facts.text_ascii
def over_ascii(rd, octet, rest, low):
  %Equal.sym(String, Utf8.text(octet <> rest), SCon{Chr{octet}, Utf8.text(rest)},
      Facts.text_ascii(octet, rest, Equal.sym(Bool, U32.is_lt(octet, 128), True{}, low))) :
    {Read.run(_, rd) == over(Read.feed(Chr{octet}, rd), rest) : Maybe<&2, V.Json>}
  {==}

# --- what an octet is ---

# whether a character is no part of a word
def delim(cls: Lex.Class) -> Bool:  # noqa: L001 only proofs read it
  match cls:
    case Lex.COther{}:
      False{}
    case _:
      True{}

# a U32 that is one under 128 is under 128
law eq_low:
  for +octet: U32
  for +code: U32
  for same: {U32.is_eq(octet, code) == True{} : Bool}
  for +low: {U32.is_lt(code, 128) == True{} : Bool}
  {U32.is_lt(octet, 128) == True{} : Bool}

# by equality of the two
def eq_low(octet, code, same, low):
  %Equal.sym(U32, octet, code, Text.number_equal(octet, code, same)) : {U32.is_lt(_, 128) == True{} : Bool}
  low

# what is no part of a word is ASCII, told comparison by comparison
law kind_low.on:
  for +o: U32
  for b1: Bool
  for b2: Bool
  for b3: Bool
  for b4: Bool
  for b5: Bool
  for b6: Bool
  for b7: Bool
  for b8: Bool
  for b9: Bool
  for b10: Bool
  for b11: Bool
  for b12: Bool
  for e1: {U32.is_eq(o, 91) == b1 : Bool}
  for e2: {U32.is_eq(o, 93) == b2 : Bool}
  for e3: {U32.is_eq(o, 123) == b3 : Bool}
  for e4: {U32.is_eq(o, 125) == b4 : Bool}
  for e5: {U32.is_eq(o, 58) == b5 : Bool}
  for e6: {U32.is_eq(o, 44) == b6 : Bool}
  for e7: {U32.is_eq(o, 34) == b7 : Bool}
  for e8: {U32.is_eq(o, 92) == b8 : Bool}
  for e9: {U32.is_eq(o, 32) == b9 : Bool}
  for e10: {U32.is_eq(o, 10) == b10 : Bool}
  for e11: {U32.is_eq(o, 13) == b11 : Bool}
  for e12: {U32.is_eq(o, 9) == b12 : Bool}
  for hh: {delim(Read.kind.at(b1, b2, b3, b4, b5, b6, Read.kind.other(b7, b8, b9, b10, b11, b12))) == True{}
    : Bool}
  {U32.is_lt(o, 128) == True{} : Bool}

# by the first that holds
def kind_low.on(
  o,
  b1,
  b2,
  b3,
  b4,
  b5,
  b6,
  b7,
  b8,
  b9,
  b10,
  b11,
  b12,
  e1,
  e2,
  e3,
  e4,
  e5,
  e6,
  e7,
  e8,
  e9,
  e10,
  e11,
  e12,
  hh
):
  match b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12:
    case True{} _ _ _ _ _ _ _ _ _ _ _:
      eq_low(o, 91, e1, {==})
    case False{} True{} _ _ _ _ _ _ _ _ _ _:
      eq_low(o, 93, e2, {==})
    case False{} False{} True{} _ _ _ _ _ _ _ _ _:
      eq_low(o, 123, e3, {==})
    case False{} False{} False{} True{} _ _ _ _ _ _ _ _:
      eq_low(o, 125, e4, {==})
    case False{} False{} False{} False{} True{} _ _ _ _ _ _ _:
      eq_low(o, 58, e5, {==})
    case False{} False{} False{} False{} False{} True{} _ _ _ _ _ _:
      eq_low(o, 44, e6, {==})
    case False{} False{} False{} False{} False{} False{} True{} _ _ _ _ _:
      eq_low(o, 34, e7, {==})
    case False{} False{} False{} False{} False{} False{} False{} True{} _ _ _ _:
      eq_low(o, 92, e8, {==})
    case False{} False{} False{} False{} False{} False{} False{} False{} True{} _ _ _:
      eq_low(o, 32, e9, {==})
    case False{} False{} False{} False{} False{} False{} False{} False{} False{} True{} _ _:
      eq_low(o, 10, e10, {==})
    case False{} False{} False{} False{} False{} False{} False{} False{} False{} False{} True{} _:
      eq_low(o, 13, e11, {==})
    case False{} False{} False{} False{} False{} False{} False{} False{} False{} False{} False{} True{}:
      eq_low(o, 9, e12, {==})
    case False{} False{} False{} False{} False{} False{} False{} False{} False{} False{} False{} False{}:
      Empty.absurd({U32.is_lt(o, 128) == True{} : Bool}, Bools.impossible(hh))

# what is no part of a word is ASCII
law kind_low:
  for +o: U32
  for hh: {delim(Read.kind(o)) == True{} : Bool}
  {U32.is_lt(o, 128) == True{} : Bool}

# by each comparison
def kind_low(o, hh):
  kind_low.on(o, U32.is_eq(o, 91), U32.is_eq(o, 93), U32.is_eq(o, 123), U32.is_eq(o, 125), U32.is_eq(o, 58),
    U32.is_eq(o, 44), U32.is_eq(o, 34), U32.is_eq(o, 92), U32.is_eq(o, 32), U32.is_eq(o, 10), U32.is_eq(o, 13),
    U32.is_eq(o, 9), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, hh)

# --- blanks ---

# a blank is no part of a word
law blank_delim:
  for cls: Lex.Class
  for hh: {Walk.blank(cls) == True{} : Bool}
  {delim(cls) == True{} : Bool}

# by the class
def blank_delim(cls, hh):
  match cls:
    case Lex.COther{}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
    case Lex.CPunct{_}:
      {==}
    case Lex.CQuote{}:
      {==}
    case Lex.CBack{}:
      {==}
    case Lex.CSpace{}:
      {==}

# a blank leaves the reader between tokens as it was
law blank_fed:
  for cls: Lex.Class
  for +ch: Char
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for hh: {Walk.blank(cls) == True{} : Bool}
  {Read.between(cls, ch, top, more) == Read.idle(top, more) : Read.Read}

# by the class
def blank_fed(cls, ch, top, more, hh):
  match cls:
    case Lex.CSpace{}:
      {==}
    case Lex.COther{}:
      Empty.absurd({Read.between(Lex.COther{}, ch, top, more) == Read.idle(top, more) : Read.Read},
        Bools.impossible(hh))
    case Lex.CPunct{+t}:
      Empty.absurd({Read.between(Lex.CPunct{t}, ch, top, more) == Read.idle(top, more) : Read.Read},
        Bools.impossible(hh))
    case Lex.CQuote{}:
      Empty.absurd({Read.between(Lex.CQuote{}, ch, top, more) == Read.idle(top, more) : Read.Read},
        Bools.impossible(hh))
    case Lex.CBack{}:
      Empty.absurd({Read.between(Lex.CBack{}, ch, top, more) == Read.idle(top, more) : Read.Read},
        Bools.impossible(hh))

# where the blanks end: the words as they were, the octet seen, and the reader
# between tokens the same there
def Blanked(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  seen: Walk.Seen
) -> Type:
  match seen:
    case Walk.Seen{words, +l, +a, +octet}:
      {words == Held.held(tree) : Array<U32>} &
      {octet == seen.at(tree, l, a) : U32} &
      {over(Read.idle(top, more), view(tree, left, at)) == over(Read.idle(top, more), view(tree, l, a))
        : Maybe<&2, V.Json>}

# one blank before those after it
law blanks.skip:
  for +tree: Held.Tree
  for +left: Nat
  for +at: U32
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for +e: {Walk.blank(Read.kind(Held.octet(tree, at))) == True{} : Bool}
  for seen: Walk.Seen
  for rest: Blanked(tree, left, U32.add(at, 1), top, more, seen)
  Blanked(tree, 1n+left, at, top, more, seen)

# the reader passes it too
def blanks.skip(tree, left, at, top, more, e, seen, rest):
  match seen:
    case Walk.Seen{words, +l, +a, +octet}:
      (same, pair) = rest
      (here, onward) = pair
      +o = Held.octet(tree, at)
      +next = view(tree, left, U32.add(at, 1))
      (same, (here,
        Equal.trans(Maybe<&2, V.Json>, over(Read.idle(top, more), o <> next),
          over(Read.idle(top, more), next), over(Read.idle(top, more), view(tree, l, a)),
          Equal.trans(Maybe<&2, V.Json>, over(Read.idle(top, more), o <> next),
            over(Read.feed(Chr{o}, Read.idle(top, more)), next), over(Read.idle(top, more), next),
            over_ascii(Read.idle(top, more), o, next, kind_low(o, blank_delim(Read.kind(o), e))),
            Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => over(rd, next),
              Read.between(Read.kind(o), Chr{o}, top, more), Read.idle(top, more),
              blank_fed(Read.kind(o), Chr{o}, top, more, e))),
          onward)))

# the blanks from a place, by whether the octet there is one
law blanks.on:
  for left: Nat
  for +tree: Held.Tree
  for +at: U32
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for on: Bool
  for +e: {Walk.blank(Read.kind(Held.octet(tree, at))) == on : Bool}
  Blanked(tree, left, at, top, more,
    Walk.blanks.go(left, Walk.Mark{Held.held(tree), Held.octet(tree, at), on}, at))

# by induction on what is left
def blanks.on(left, tree, at, top, more, on, e):
  match left on:
    case 0n _:
      ({==}, ({==}, {==}))
    case 1n+left False{}:
      ({==}, ({==}, {==}))
    case 1n+(+left) True{}:
      +_o = Held.octet(tree, at)
      %Held.peek_same(tree, U32.add(at, 1)) :
        Blanked(tree, 1n+left, at, top, more, Walk.blanks.go(left, Walk.mark.blank(_), U32.add(at, 1)))
      blanks.skip(tree, left, at, top, more, e,
        Walk.blanks.go(left, Walk.mark.blank((Held.held(tree), Held.octet(tree, U32.add(at, 1)))), U32.add(at, 1)),
        blanks.on(left, tree, U32.add(at, 1), top, more, Walk.blank(Read.kind(Held.octet(tree, U32.add(at, 1)))),
          {==}))

# the blanks before the next token
law next_blanked:
  for +tree: Held.Tree
  for +left: Nat
  for +at: U32
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  Blanked(tree, left, at, top, more, Walk.next(Walk.Cur{Held.held(tree), left, at}))

# by blanks.on
def next_blanked(tree, left, at, top, more):
  %Held.peek_same(tree, at) : Blanked(tree, left, at, top, more, Walk.blanks.go(left, Walk.mark.blank(_), at))
  blanks.on(left, tree, at, top, more, Walk.blank(Read.kind(Held.octet(tree, at))), {==})

# --- tokens ---

# the class of a punctuation by the number the walk gives it
def class.of(+n: U32) -> Lex.Class:
  Bool.pick(Lex.Class, U32.is_eq(n, 1), Lex.CPunct{Lex.TOpenArr{}},
    Bool.pick(Lex.Class, U32.is_eq(n, 2), Lex.CPunct{Lex.TCloseArr{}},
    Bool.pick(Lex.Class, U32.is_eq(n, 3), Lex.CPunct{Lex.TOpenObj{}},
    Bool.pick(Lex.Class, U32.is_eq(n, 4), Lex.CPunct{Lex.TCloseObj{}},
    Bool.pick(Lex.Class, U32.is_eq(n, 5), Lex.CPunct{Lex.TColon{}},
    Bool.pick(Lex.Class, U32.is_eq(n, 6), Lex.CPunct{Lex.TComma{}}, Lex.CQuote{}))))))

# where the reader is once it has that punctuation
def passed(+want: U32, top: Read.Top, more: List<&2, Parse.Frame>) -> Read.Read:  # noqa: L001 only proofs read it
  Read.between(class.of(want), Chr{0}, top, more)

# a punctuation's number tells its class
law class_back:
  for cls: Lex.Class
  for +n: U32
  for +same: {U32.is_eq(Walk.punct(cls), n) == True{} : Bool}
  for +some: {U32.is_eq(n, 0) == False{} : Bool}
  {class.of(n) == cls : Lex.Class}

# by the class
def class_back(cls, n, same, some):
  match cls:
    case Lex.CPunct{Lex.TOpenArr{}}:
      +one = Text.number_equal(1, n, same)
      %one : {class.of(_) == Lex.CPunct{Lex.TOpenArr{}} : Lex.Class}
      {==}
    case Lex.CPunct{Lex.TCloseArr{}}:
      +one = Text.number_equal(2, n, same)
      %one : {class.of(_) == Lex.CPunct{Lex.TCloseArr{}} : Lex.Class}
      {==}
    case Lex.CPunct{Lex.TOpenObj{}}:
      +one = Text.number_equal(3, n, same)
      %one : {class.of(_) == Lex.CPunct{Lex.TOpenObj{}} : Lex.Class}
      {==}
    case Lex.CPunct{Lex.TCloseObj{}}:
      +one = Text.number_equal(4, n, same)
      %one : {class.of(_) == Lex.CPunct{Lex.TCloseObj{}} : Lex.Class}
      {==}
    case Lex.CPunct{Lex.TColon{}}:
      +one = Text.number_equal(5, n, same)
      %one : {class.of(_) == Lex.CPunct{Lex.TColon{}} : Lex.Class}
      {==}
    case Lex.CPunct{Lex.TComma{}}:
      +one = Text.number_equal(6, n, same)
      %one : {class.of(_) == Lex.CPunct{Lex.TComma{}} : Lex.Class}
      {==}
    case Lex.CPunct{Lex.TStr{+s}}:
      +one = Text.number_equal(0, n, same)
      Empty.absurd({class.of(n) == Lex.CPunct{Lex.TStr{s}} : Lex.Class},
        Bools.impossible(Equal.sym(Bool, True{}, False{},
        %Equal.sym(U32, 0, n, one) : {U32.is_eq(_, 0) == False{} : Bool}
        some)))
    case Lex.CPunct{Lex.TWord{+raw}}:
      +one = Text.number_equal(0, n, same)
      Empty.absurd({class.of(n) == Lex.CPunct{Lex.TWord{raw}} : Lex.Class},
        Bools.impossible(Equal.sym(Bool, True{}, False{},
        %Equal.sym(U32, 0, n, one) : {U32.is_eq(_, 0) == False{} : Bool}
        some)))
    case Lex.CPunct{Lex.TBad{}}:
      +one = Text.number_equal(0, n, same)
      Empty.absurd({class.of(n) == Lex.CPunct{Lex.TBad{}} : Lex.Class},
        Bools.impossible(Equal.sym(Bool, True{}, False{},
        %Equal.sym(U32, 0, n, one) : {U32.is_eq(_, 0) == False{} : Bool}
        some)))
    case Lex.CQuote{}:
      +one = Text.number_equal(7, n, same)
      %one : {class.of(_) == Lex.CQuote{} : Lex.Class}
      {==}
    case Lex.CBack{}:
      +one = Text.number_equal(0, n, same)
      Empty.absurd({class.of(n) == Lex.CBack{} : Lex.Class}, Bools.impossible(Equal.sym(Bool, True{}, False{},
        %Equal.sym(U32, 0, n, one) : {U32.is_eq(_, 0) == False{} : Bool}
        some)))
    case Lex.CSpace{}:
      +one = Text.number_equal(0, n, same)
      Empty.absurd({class.of(n) == Lex.CSpace{} : Lex.Class}, Bools.impossible(Equal.sym(Bool, True{}, False{},
        %Equal.sym(U32, 0, n, one) : {U32.is_eq(_, 0) == False{} : Bool}
        some)))
    case Lex.COther{}:
      +one = Text.number_equal(0, n, same)
      Empty.absurd({class.of(n) == Lex.COther{} : Lex.Class}, Bools.impossible(Equal.sym(Bool, True{}, False{},
        %Equal.sym(U32, 0, n, one) : {U32.is_eq(_, 0) == False{} : Bool}
        some)))

# a punctuation is no part of a word
law punct_delim:
  for cls: Lex.Class
  for +n: U32
  for +same: {U32.is_eq(Walk.punct(cls), n) == True{} : Bool}
  for +some: {U32.is_eq(n, 0) == False{} : Bool}
  {delim(cls) == True{} : Bool}

# by the class
def punct_delim(cls, n, same, some):
  match cls:
    case Lex.COther{}:
      +one = Text.number_equal(0, n, same)
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(Equal.sym(Bool, True{}, False{},
        %Equal.sym(U32, 0, n, one) : {U32.is_eq(_, 0) == False{} : Bool}
        some)))
    case Lex.CPunct{_}:
      {==}
    case Lex.CQuote{}:
      {==}
    case Lex.CBack{}:
      {==}
    case Lex.CSpace{}:
      {==}

# the character doesn't tell what a punctuation does
law between_any:
  for cls: Lex.Class
  for +one: Char
  for +two: Char
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for +hh: {delim(cls) == True{} : Bool}
  {Read.between(cls, one, top, more) == Read.between(cls, two, top, more) : Read.Read}

# by the class
def between_any(cls, one, two, top, more, hh):
  match cls:
    case Lex.COther{}:
      Empty.absurd({Read.between(Lex.COther{}, one, top, more) == Read.between(Lex.COther{}, two, top, more)
        : Read.Read}, Bools.impossible(hh))
    case Lex.CPunct{_}:
      {==}
    case Lex.CQuote{}:
      {==}
    case Lex.CBack{}:
      {==}
    case Lex.CSpace{}:
      {==}

# the reader over an octet that is this punctuation
law over_punct:
  for +o: U32
  for +rest: List<&2, U32>
  for +want: U32
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for +same: {U32.is_eq(Walk.punct(Read.kind(o)), want) == True{} : Bool}
  for +some: {U32.is_eq(want, 0) == False{} : Bool}
  {over(Read.idle(top, more), o <> rest) == over(passed(want, top, more), rest) : Maybe<&2, V.Json>}

# it is ASCII, and the reader takes it between tokens
def over_punct(o, rest, want, top, more, same, some):
  +_cls = {Read.kind(o) : Lex.Class}
  +stops = punct_delim(Read.kind(o), want, same, some)
  Equal.trans(Maybe<&2, V.Json>, over(Read.idle(top, more), o <> rest),
    over(Read.feed(Chr{o}, Read.idle(top, more)), rest), over(passed(want, top, more), rest),
    over_ascii(Read.idle(top, more), o, rest, kind_low(o, stops)),
    Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => over(rd, rest),
      Read.between(Read.kind(o), Chr{o}, top, more), passed(want, top, more),
      Equal.trans(Read.Read, Read.between(Read.kind(o), Chr{o}, top, more),
        Read.between(Read.kind(o), Chr{0}, top, more), passed(want, top, more),
        between_any(Read.kind(o), Chr{o}, Chr{0}, top, more, stops),
        Equal.cong(Lex.Class, Read.Read, c => Read.between(c, Chr{0}, top, more), Read.kind(o), class.of(want),
          Equal.sym(Lex.Class, class.of(want), Read.kind(o), class_back(Read.kind(o), want, same, some))))))

# where a token was looked for: the words as they were, and the reader past it
# when it stood there, else at the same place as after the blanks
def Tokened(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +want: U32,
  past: Walk.Past
) -> Type:
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      {words == Held.held(tree) : Array<U32>} &
      {over(Read.idle(top, more), view(tree, left, at)) == over(passed(want, top, more), view(tree, l, a))
        : Maybe<&2, V.Json>}
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      {words == Held.held(tree) : Array<U32>} &
      {over(Read.idle(top, more), view(tree, left, at)) == over(Read.idle(top, more), view(tree, l, a))
        : Maybe<&2, V.Json>}

# the octet seen, passed when it is the one asked for
law token_on:
  for +tree: Held.Tree
  for +left: Nat
  for +at: U32
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for +want: U32
  for +l: Nat
  for +a: U32
  for +same: Bool
  for +e: {U32.is_eq(Walk.punct(Read.kind(seen.at(tree, l, a))), want) == same : Bool}
  for +some: {U32.is_eq(want, 0) == False{} : Bool}
  for +onward: {over(Read.idle(top, more), view(tree, left, at)) == over(Read.idle(top, more), view(tree, l, a))
    : Maybe<&2, V.Json>}
  Tokened(tree, left, at, top, more, want, Walk.pass.on(same, l, Held.held(tree), a))

# past the end nothing is that punctuation
def token_on(tree, left, at, top, more, want, l, a, same, e, some, onward):
  match l same:
    case +l False{}:
      ({==}, onward)
    case 0n True{}:
      Empty.absurd(Tokened(tree, left, at, top, more, want, Walk.pass.on(True{}, 0n, Held.held(tree), a)),
        Bools.impossible(Equal.sym(Bool, True{}, False{},
          %Equal.sym(U32, 0, want, Text.number_equal(0, want, e)) : {U32.is_eq(_, 0) == False{} : Bool}
          some)))
    case 1n+(+l) True{}:
      +o = Held.octet(tree, a)
      +rest = view(tree, l, U32.add(a, 1))
      ({==}, Equal.trans(Maybe<&2, V.Json>, over(Read.idle(top, more), view(tree, left, at)),
        over(Read.idle(top, more), o <> rest), over(passed(want, top, more), rest), onward,
        over_punct(o, rest, want, top, more, e, some)))

# by the octet seen after the blanks
law token_seen:
  for +tree: Held.Tree
  for +left: Nat
  for +at: U32
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for +want: U32
  for +some: {U32.is_eq(want, 0) == False{} : Bool}
  for seen: Walk.Seen
  for blanked: Blanked(tree, left, at, top, more, seen)
  Tokened(tree, left, at, top, more, want, Walk.token.on(seen, want))

# by token_on
def token_seen(tree, left, at, top, more, want, some, seen, blanked):
  match seen:
    case Walk.Seen{words, +l, +a, +octet}:
      (same, pair) = blanked
      (here, onward) = pair
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Tokened(tree, left, at, top, more, want,
          Walk.pass.on(U32.is_eq(Walk.punct(Read.kind(octet)), want), l, _, a))
      %Equal.sym(U32, octet, seen.at(tree, l, a), here) :
        Tokened(tree, left, at, top, more, want,
          Walk.pass.on(U32.is_eq(Walk.punct(Read.kind(_)), want), l, Held.held(tree), a))
      token_on(tree, left, at, top, more, want, l, a,
        U32.is_eq(Walk.punct(Read.kind(seen.at(tree, l, a))), want), {==}, some, onward)

# the next token, when it is the one asked for
law token_ok:
  for +tree: Held.Tree
  for +left: Nat
  for +at: U32
  for +top: Read.Top
  for +more: List<&2, Parse.Frame>
  for +want: U32
  for +some: {U32.is_eq(want, 0) == False{} : Bool}
  Tokened(tree, left, at, top, more, want, Walk.token(Walk.Cur{Held.held(tree), left, at}, want))

# by next_blanked and token_seen
def token_ok(tree, left, at, top, more, want, some):
  token_seen(tree, left, at, top, more, want, some, Walk.next(Walk.Cur{Held.held(tree), left, at}),
    next_blanked(tree, left, at, top, more))
