# A reader that is inside a text goes on the same whatever is open around it:
# a fresh reader given a text's characters tells what the real one, at any
# place, does with them.
import Base
import ezjson@1.13.0.0/src/lex.bend as Lex
import ezjson@1.13.0.0/src/octets.bend as Octets
import ezjson@1.13.0.0/src/parse.bend as Parse
import ezjson@1.13.0.0/src/read.bend as Read
import ezjson@1.13.0.0/src/utf8.bend as Utf8
import ezjson@1.13.0.0/src/value.bend as V
import ../../facts/bools.bend as Bools

# --- the states of a reader inside a text ---

# what of a text a reader can be inside of
type Inner is Data:  # noqa: L001 only proofs read it
  IStr{}
  IEsc{}
  IUni{left: Nat, acc: U32}
  IHi{hi: U32}
  IHiEsc{hi: U32}
  ILo{left: Nat, acc: U32, hi: U32}

# the reader's mode there
def mode.of(m: Inner) -> Lex.Mode:
  match m:
    case IStr{}:
      Lex.Str{}
    case IEsc{}:
      Lex.Esc{}
    case IUni{left, acc}:
      Lex.Uni{left, acc}
    case IHi{hi}:
      Lex.Hi{hi}
    case IHiEsc{hi}:
      Lex.HiEsc{hi}
    case ILo{left, acc, hi}:
      Lex.Lo{left, acc, hi}

# a text going on, refused, or over
type St is Data:  # noqa: L001 only proofs read it
  In{m: Inner, buf: List<&2, Char>}
  Spoilt{}
  Said{txt: String}

# whether the text is over
def done(s: St) -> Bool:  # noqa: L001 only proofs read it
  match s:
    case Said{_}:
      True{}
    case _:
      False{}

# the reader that was given the text alone
def fresh(s: St) -> Read.Read:  # noqa: L001 only proofs read it
  match s:
    case In{m, buf}:
      Read.Read{mode.of(m), buf, Read.Start{}, []}
    case Spoilt{}:
      Read.bad()
    case Said{txt}:
      Read.idle(Read.Root{V.JStr{txt}}, [])

# the reader with these open around the text
def real(top: Read.Top, more: List<&2, Parse.Frame>, s: St) -> Read.Read:  # noqa: L001 only proofs read it
  match s:
    case In{m, buf}:
      Read.Read{mode.of(m), buf, top, more}
    case Spoilt{}:
      Read.bad()
    case Said{txt}:
      Read.put.str(txt, top, more)

# --- one character ---

# both readers come to the same state
def Rel(+top: Read.Top, +more: List<&2, Parse.Frame>, +one: Read.Read, +two: Read.Read) -> Type:  # noqa: L001
  &s: St -> {one == fresh(s) : Read.Read} & {two == real(top, more, s) : Read.Read}

# the same, of what a lexer's step gives
def Lexed(+top: Read.Top, +more: List<&2, Parse.Frame>, +lx: Lex.Lex) -> Type:  # noqa: L001 only proofs read it
  Rel(top, more, Read.in_esc(lx, Read.Start{}, []), Read.in_esc(lx, top, more))

# an escape that stands for a character, or none
def escape_put(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  mb: Maybe<&2, Char>,
  +buf: List<&2, Char>
) -> Lexed(top, more, Lex.escape.put(mb, buf, [])):
  match mb:
    case Some{ch}:
      (In{IStr{}, ch <> buf}, ({==}, {==}))
    case None{}:
      (Spoilt{}, ({==}, {==}))

# after a backslash, by whether a `u` came
def escape_go(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +ch: Char,
  +buf: List<&2, Char>,
  is_u: Bool
) -> Lexed(top, more, Lex.escape.go(ch, buf, [], is_u)):
  match is_u:
    case True{}:
      (In{IUni{3n, 0}, buf}, ({==}, {==}))
    case False{}:
      escape_put(top, more, Lex.unescape(ch), buf)

# a code point, by what it is
def unicode_end(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +cp: U32,
  +buf: List<&2, Char>,
  key: Lex.Sur
) -> Lexed(top, more, Lex.unicode.end.go(cp, buf, [], key)):
  match key:
    case Lex.SOk{}:
      (In{IStr{}, Char.from_u32(cp) <> buf}, ({==}, {==}))
    case Lex.SHi{}:
      (In{IHi{cp}, buf}, ({==}, {==}))
    case Lex.SLo{}:
      (In{IStr{}, Lex.unicode.lone() <> buf}, ({==}, {==}))

# a hex digit of an escape
def unicode_put(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  left: Nat,
  +acc: U32,
  +dig: U32,
  +buf: List<&2, Char>
) -> Lexed(top, more, Lex.unicode.put(left, acc, dig, buf, [])):
  match left:
    case 0n:
      unicode_end(top, more, (acc * 16 + dig : U32), buf, Lex.unicode.sur((acc * 16 + dig : U32)))
    case 1n+p:
      (In{IUni{p, (acc * 16 + dig : U32)}, buf}, ({==}, {==}))

# by whether it is one
def unicode_go(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +acc: U32,
  +ch: Char,
  +buf: List<&2, Char>,
  ok: Bool
) -> Lexed(top, more, Lex.unicode.go(left, acc, ch, buf, [], ok)):
  match ok:
    case True{}:
      unicode_put(top, more, left, acc, Lex.hex(ch), buf)
    case False{}:
      (Spoilt{}, ({==}, {==}))

# the second escape of a pair, by what its code point is
def low_end(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +lo: U32,
  +hi: U32,
  +buf: List<&2, Char>,
  key: Lex.Sur
) -> Lexed(top, more, Lex.unicode.low.end.go(lo, hi, buf, [], key)):
  match key:
    case Lex.SLo{}:
      (In{IStr{}, Char.from_u32(Lex.unicode.pair(hi, lo)) <> buf}, ({==}, {==}))
    case Lex.SOk{}:
      unicode_end(top, more, lo, Lex.unicode.lone() <> buf, Lex.SOk{})
    case Lex.SHi{}:
      unicode_end(top, more, lo, Lex.unicode.lone() <> buf, Lex.SHi{})

# a hex digit of it
def low_put(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  left: Nat,
  +acc: U32,
  +hi: U32,
  +dig: U32,
  +buf: List<&2, Char>
) -> Lexed(top, more, Lex.unicode.low.put(left, acc, hi, dig, buf, [])):
  match left:
    case 0n:
      low_end(top, more, (acc * 16 + dig : U32), hi, buf, Lex.unicode.sur((acc * 16 + dig : U32)))
    case 1n+p:
      (In{ILo{p, (acc * 16 + dig : U32), hi}, buf}, ({==}, {==}))

# by whether it is one
def low_go(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +acc: U32,
  +hi: U32,
  +ch: Char,
  +buf: List<&2, Char>,
  ok: Bool
) -> Lexed(top, more, Lex.unicode.low.go(left, acc, hi, ch, buf, [], ok)):
  match ok:
    case True{}:
      low_put(top, more, left, acc, hi, Lex.hex(ch), buf)
    case False{}:
      (Spoilt{}, ({==}, {==}))

# a character of the text, by whether it is a control one
def str_go(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +ch: Char,
  +buf: List<&2, Char>,
  ctrl: Bool
) -> Lexed(top, more, Lex.step.str.go(ch, buf, [], ctrl)):
  match ctrl:
    case True{}:
      (Spoilt{}, ({==}, {==}))
    case False{}:
      (In{IStr{}, ch <> buf}, ({==}, {==}))

# after a high surrogate and a backslash, by whether a `u` came
def hiesc_go(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +ch: Char,
  +hi: U32,
  +buf: List<&2, Char>,
  is_u: Bool
) -> Lexed(top, more, Lex.step.hiesc.go(ch, hi, buf, [], is_u)):
  match is_u:
    case True{}:
      (In{ILo{3n, 0, hi}, buf}, ({==}, {==}))
    case False{}:
      escape_put(top, more, Lex.unescape(ch), Lex.unicode.lone() <> buf)

# a character of an escape
def lex_esc(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  cls: Lex.Class,
  +ch: Char,
  +buf: List<&2, Char>
) -> Lexed(top, more, Lex.step(Lex.Esc{}, cls, ch, buf, [])):
  match cls:
    case Lex.CPunct{_}:
      escape_go(top, more, ch, buf, U32.is_eq(Char.to_u32(ch), 117))
    case Lex.CQuote{}:
      escape_go(top, more, ch, buf, U32.is_eq(Char.to_u32(ch), 117))
    case Lex.CBack{}:
      escape_go(top, more, ch, buf, U32.is_eq(Char.to_u32(ch), 117))
    case Lex.CSpace{}:
      escape_go(top, more, ch, buf, U32.is_eq(Char.to_u32(ch), 117))
    case Lex.COther{}:
      escape_go(top, more, ch, buf, U32.is_eq(Char.to_u32(ch), 117))

# a character of a \u escape
def lex_uni(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  cls: Lex.Class,
  +left: Nat,
  +acc: U32,
  +ch: Char,
  +buf: List<&2, Char>
) -> Lexed(top, more, Lex.step(Lex.Uni{left, acc}, cls, ch, buf, [])):
  match cls:
    case Lex.CPunct{_}:
      unicode_go(top, more, left, acc, ch, buf, Lex.hex.ok(Char.to_u32(ch)))
    case Lex.CQuote{}:
      unicode_go(top, more, left, acc, ch, buf, Lex.hex.ok(Char.to_u32(ch)))
    case Lex.CBack{}:
      unicode_go(top, more, left, acc, ch, buf, Lex.hex.ok(Char.to_u32(ch)))
    case Lex.CSpace{}:
      unicode_go(top, more, left, acc, ch, buf, Lex.hex.ok(Char.to_u32(ch)))
    case Lex.COther{}:
      unicode_go(top, more, left, acc, ch, buf, Lex.hex.ok(Char.to_u32(ch)))

# a character after a high surrogate
def lex_hi(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  cls: Lex.Class,
  +hi: U32,
  +ch: Char,
  +buf: List<&2, Char>
) -> Lexed(top, more, Lex.step(Lex.Hi{hi}, cls, ch, buf, [])):
  match cls:
    case Lex.CQuote{}:
      (Said{Lex.text(Lex.unicode.lone() <> buf)}, ({==}, {==}))
    case Lex.CBack{}:
      (In{IHiEsc{hi}, buf}, ({==}, {==}))
    case Lex.CPunct{_}:
      str_go(top, more, ch, Lex.unicode.lone() <> buf, U32.is_lt(Char.to_u32(ch), 32))
    case Lex.CSpace{}:
      str_go(top, more, ch, Lex.unicode.lone() <> buf, U32.is_lt(Char.to_u32(ch), 32))
    case Lex.COther{}:
      str_go(top, more, ch, Lex.unicode.lone() <> buf, U32.is_lt(Char.to_u32(ch), 32))

# a character after a high surrogate and a backslash
def lex_hiesc(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  cls: Lex.Class,
  +hi: U32,
  +ch: Char,
  +buf: List<&2, Char>
) -> Lexed(top, more, Lex.step(Lex.HiEsc{hi}, cls, ch, buf, [])):
  match cls:
    case Lex.CPunct{_}:
      hiesc_go(top, more, ch, hi, buf, U32.is_eq(Char.to_u32(ch), 117))
    case Lex.CQuote{}:
      hiesc_go(top, more, ch, hi, buf, U32.is_eq(Char.to_u32(ch), 117))
    case Lex.CBack{}:
      hiesc_go(top, more, ch, hi, buf, U32.is_eq(Char.to_u32(ch), 117))
    case Lex.CSpace{}:
      hiesc_go(top, more, ch, hi, buf, U32.is_eq(Char.to_u32(ch), 117))
    case Lex.COther{}:
      hiesc_go(top, more, ch, hi, buf, U32.is_eq(Char.to_u32(ch), 117))

# a character of the second escape of a pair
def lex_lo(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  cls: Lex.Class,
  +left: Nat,
  +acc: U32,
  +hi: U32,
  +ch: Char,
  +buf: List<&2, Char>
) -> Lexed(top, more, Lex.step(Lex.Lo{left, acc, hi}, cls, ch, buf, [])):
  match cls:
    case Lex.CPunct{_}:
      low_go(top, more, left, acc, hi, ch, buf, Lex.hex.ok(Char.to_u32(ch)))
    case Lex.CQuote{}:
      low_go(top, more, left, acc, hi, ch, buf, Lex.hex.ok(Char.to_u32(ch)))
    case Lex.CBack{}:
      low_go(top, more, left, acc, hi, ch, buf, Lex.hex.ok(Char.to_u32(ch)))
    case Lex.CSpace{}:
      low_go(top, more, left, acc, hi, ch, buf, Lex.hex.ok(Char.to_u32(ch)))
    case Lex.COther{}:
      low_go(top, more, left, acc, hi, ch, buf, Lex.hex.ok(Char.to_u32(ch)))

# a character of the text itself, by what it is
def in_str(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  quote: Bool,
  back: Bool,
  ctrl: Bool,
  +ch: Char,
  +buf: List<&2, Char>
) -> Rel(top, more, Read.in_str(quote, back, ctrl, ch, buf, Read.Start{}, []),
  Read.in_str(quote, back, ctrl, ch, buf, top, more)):
  match quote back ctrl:
    case True{} _ _:
      (Said{Lex.text(buf)}, ({==}, {==}))
    case False{} True{} _:
      (In{IEsc{}, buf}, ({==}, {==}))
    case False{} False{} True{}:
      (Spoilt{}, ({==}, {==}))
    case False{} False{} False{}:
      (In{IStr{}, ch <> buf}, ({==}, {==}))

# a refused text stays refused, whatever comes
def lex_bad(
  cls: Lex.Class,
  +ch: Char
) -> {Lex.step(Lex.Bad{}, cls, ch, [], []) == Lex.Lex{Lex.Bad{}, [], []} : Lex.Lex}:
  match cls:
    case Lex.CPunct{_}:
      {==}
    case Lex.CQuote{}:
      {==}
    case Lex.CBack{}:
      {==}
    case Lex.CSpace{}:
      {==}
    case Lex.COther{}:
      {==}

# one character, to a text that isn't over
def one(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  s: St,
  ch: Char,
  nd: {done(s) == False{} : Bool}
) -> Rel(top, more, Read.feed(ch, fresh(s)), Read.feed(ch, real(top, more, s))):
  match s ch:
    case In{IStr{}, +buf} Chr{+cp}:
      in_str(top, more, U32.is_eq(cp, 34), U32.is_eq(cp, 92), U32.is_lt(cp, 32), Chr{cp}, buf)
    case In{IEsc{}, +buf} Chr{+cp}:
      lex_esc(top, more, Lex.classify(Chr{cp}), Chr{cp}, buf)
    case In{IUni{left, acc}, +buf} Chr{+cp}:
      lex_uni(top, more, Lex.classify(Chr{cp}), left, acc, Chr{cp}, buf)
    case In{IHi{hi}, +buf} Chr{+cp}:
      lex_hi(top, more, Lex.classify(Chr{cp}), hi, Chr{cp}, buf)
    case In{IHiEsc{hi}, +buf} Chr{+cp}:
      lex_hiesc(top, more, Lex.classify(Chr{cp}), hi, Chr{cp}, buf)
    case In{ILo{left, acc, hi}, +buf} Chr{+cp}:
      lex_lo(top, more, Lex.classify(Chr{cp}), left, acc, hi, Chr{cp}, buf)
    case Spoilt{} Chr{+cp}:
      %Equal.sym(Lex.Lex, Lex.step(Lex.Bad{}, Lex.classify(Chr{cp}), Chr{cp}, [], []), Lex.Lex{Lex.Bad{}, [], []},
          lex_bad(Lex.classify(Chr{cp}), Chr{cp})) :
        Rel(top, more, Read.in_esc(_, Read.Start{}, []), Read.in_esc(_, Read.Start{}, []))
      (Spoilt{}, ({==}, {==}))
    case Said{t} _:
      Empty.absurd(Rel(top, more, Read.feed(ch, fresh(Said{t})), Read.feed(ch, real(top, more, Said{t}))),
        Bools.impossible(Equal.sym(Bool, True{}, False{}, nd)))

# --- one octet ---

# the U+FFFD of a sequence cut short never ends a text
def Lost(+top: Read.Top, +more: List<&2, Parse.Frame>, +s: St) -> Type:  # noqa: L001 only proofs read it
  &t: St -> {done(t) == False{} : Bool} & {Read.feed(Utf8.lost(), fresh(s)) == fresh(t) : Read.Read} &
    {Read.feed(Utf8.lost(), real(top, more, s)) == real(top, more, t) : Read.Read}

# by where the text stands
def lost(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  s: St,
  nd: {done(s) == False{} : Bool}
) -> Lost(top, more, s):
  match s:
    case In{IStr{}, +buf}:
      (In{IStr{}, Utf8.lost() <> buf}, ({==}, ({==}, {==})))
    case In{IEsc{}, _}:
      (Spoilt{}, ({==}, ({==}, {==})))
    case In{IUni{_, _}, _}:
      (Spoilt{}, ({==}, ({==}, {==})))
    case In{IHi{_}, +buf}:
      (In{IStr{}, Utf8.lost() <> Lex.unicode.lone() <> buf}, ({==}, ({==}, {==})))
    case In{IHiEsc{_}, _}:
      (Spoilt{}, ({==}, ({==}, {==})))
    case In{ILo{_, _, _}, _}:
      (Spoilt{}, ({==}, ({==}, {==})))
    case Spoilt{}:
      (Spoilt{}, ({==}, ({==}, {==})))
    case Said{t}:
      Empty.absurd(Lost(top, more, Said{t}), Bools.impossible(Equal.sym(Bool, True{}, False{}, nd)))

# a text is over only between characters
def Between(ended: Bool, utf: Utf8.Utf) -> Type:  # noqa: L001 only proofs read it
  match ended:
    case True{}:
      {utf == Utf8.Whole{} : Utf8.Utf}
    case False{}:
      Unit

# where both readers stand once a step's characters are in
def Stepped(+top: Read.Top, +more: List<&2, Parse.Frame>, +s: St, step: Utf8.Step) -> Type:  # noqa: L001
  match step:
    case Utf8.Step{+chars, +utf}:
      &t: St -> {Octets.feed(chars, fresh(s)) == fresh(t) : Read.Read} &
        {Octets.feed(chars, real(top, more, s)) == real(top, more, t) : Read.Read} & Between(done(t), utf)

# between characters, any state does
def between_whole(ended: Bool) -> Between(ended, Utf8.Whole{}):  # noqa: L001 only proofs read it
  match ended:
    case True{}:
      {==}
    case False{}:
      Unit{}

# a state that isn't over needs nothing of the decoder
def between_open(ended: Bool, +utf: Utf8.Utf, nd: {ended == False{} : Bool}) -> Between(ended, utf):  # noqa: L001
  match ended:
    case True{}:
      Empty.absurd({utf == Utf8.Whole{} : Utf8.Utf}, Bools.impossible(Equal.sym(Bool, True{}, False{}, nd)))
    case False{}:
      Unit{}

# no character
def fed.none(
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  +utf: Utf8.Utf,
  nd: {done(s) == False{} : Bool}
) -> Stepped(top, more, s, Utf8.Step{"", utf}):
  (s, ({==}, ({==}, between_open(done(s), utf, nd))))

# the step's proof from the character's
def fed.one.of(
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  +ch: Char,
  got: Rel(top, more, Read.feed(ch, fresh(s)), Read.feed(ch, real(top, more, s)))
) -> Stepped(top, more, s, Utf8.Step{SCon{ch, ""}, Utf8.Whole{}}):
  (+t, pair) = got
  (alone, open) = pair
  (t, (alone, (open, between_whole(done(t)))))

# one character, between characters after it
def fed.one(
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  +ch: Char,
  nd: {done(s) == False{} : Bool}
) -> Stepped(top, more, s, Utf8.Step{SCon{ch, ""}, Utf8.Whole{}}):
  fed.one.of(top, more, s, ch, one(top, more, s, ch, nd))

# the step's proof from the lost character's
def fed.lost.of(
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  +utf: Utf8.Utf,
  got: Lost(top, more, s)
) -> Stepped(top, more, s, Utf8.Step{SCon{Utf8.lost(), ""}, utf}):
  (+t, rest) = got
  (still, pair) = rest
  (alone, open) = pair
  (t, (alone, (open, between_open(done(t), utf, still))))

# the U+FFFD alone
def fed.lost(
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  +utf: Utf8.Utf,
  nd: {done(s) == False{} : Bool}
) -> Stepped(top, more, s, Utf8.Step{SCon{Utf8.lost(), ""}, utf}):
  fed.lost.of(top, more, s, utf, lost(top, more, s, nd))

# the second character, given where the first left the readers
def fed.both.next(
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  +t: St,
  +ch: Char,
  alone: {Read.feed(Utf8.lost(), fresh(s)) == fresh(t) : Read.Read},
  open: {Read.feed(Utf8.lost(), real(top, more, s)) == real(top, more, t) : Read.Read},
  got: Rel(top, more, Read.feed(ch, fresh(t)), Read.feed(ch, real(top, more, t)))
) -> Stepped(top, more, s, Utf8.Step{SCon{Utf8.lost(), SCon{ch, ""}}, Utf8.Whole{}}):
  (+u, pair) = got
  (next_alone, next_open) = pair
  (u, (
    %Equal.sym(Read.Read, Read.feed(Utf8.lost(), fresh(s)), fresh(t), alone) :
      {Read.feed(ch, _) == fresh(u) : Read.Read}
    next_alone,
    (%Equal.sym(Read.Read, Read.feed(Utf8.lost(), real(top, more, s)), real(top, more, t), open) :
      {Read.feed(ch, _) == real(top, more, u) : Read.Read}
    next_open,
    between_whole(done(u)))))

# the first character's proof, then the second's
def fed.both.of(
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  +ch: Char,
  got: Lost(top, more, s)
) -> Stepped(top, more, s, Utf8.Step{SCon{Utf8.lost(), SCon{ch, ""}}, Utf8.Whole{}}):
  (+t, rest) = got
  (still, pair) = rest
  (alone, open) = pair
  fed.both.next(top, more, s, t, ch, alone, open, one(top, more, t, ch, still))

# the U+FFFD and one more
def fed.both(
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  +ch: Char,
  nd: {done(s) == False{} : Bool}
) -> Stepped(top, more, s, Utf8.Step{SCon{Utf8.lost(), SCon{ch, ""}}, Utf8.Whole{}}):
  fed.both.of(top, more, s, ch, lost(top, more, s, nd))

# an octet between characters
def step_lead(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  +octet: U32,
  ld: Utf8.Lead,
  nd: {done(s) == False{} : Bool}
) -> Stepped(top, more, s, Utf8.step.lead(octet, ld)):
  match ld:
    case Utf8.Ascii{}:
      fed.one(top, more, s, Chr{octet}, nd)
    case Utf8.Stray{}:
      fed.lost(top, more, s, Utf8.Whole{}, nd)
    case Utf8.Opens{cp, left, lo, hi}:
      fed.none(top, more, s, Utf8.Part{cp, left, lo, hi}, nd)

# the same after a sequence cut short
def step_cut(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  +octet: U32,
  ld: Utf8.Lead,
  nd: {done(s) == False{} : Bool}
) -> Stepped(top, more, s, Utf8.step.cut(Utf8.step.lead(octet, ld))):
  match ld:
    case Utf8.Ascii{}:
      fed.both(top, more, s, Chr{octet}, nd)
    case Utf8.Stray{}:
      fed.both(top, more, s, Utf8.lost(), nd)
    case Utf8.Opens{cp, left, lo, hi}:
      fed.lost(top, more, s, Utf8.Part{cp, left, lo, hi}, nd)

# an octet that goes on with a sequence
def step_more(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  +cp: U32,
  left: Nat,
  nd: {done(s) == False{} : Bool}
) -> Stepped(top, more, s, Utf8.step.more(cp, left)):
  match left:
    case 0n:
      fed.one(top, more, s, Chr{cp}, nd)
    case 1n+n:
      fed.none(top, more, s, Utf8.Part{cp, n, 128, 191}, nd)

# an octet in a sequence, by whether it fits
def step_part(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  fits: Bool,
  +cp: U32,
  +left: Nat,
  +octet: U32,
  nd: {done(s) == False{} : Bool}
) -> Stepped(top, more, s, Utf8.step.part(fits, cp, left, octet)):
  match fits:
    case True{}:
      step_more(top, more, s, Utf8.add(cp, octet), left, nd)
    case False{}:
      step_cut(top, more, s, octet, Utf8.lead(octet), nd)

# one octet, from wherever the decoding stands
def octet(  # noqa: L001 only proofs read it
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +s: St,
  utf: Utf8.Utf,
  +o: U32,
  nd: {done(s) == False{} : Bool}
) -> Stepped(top, more, s, Utf8.step(utf, o)):
  match utf:
    case Utf8.Whole{}:
      step_lead(top, more, s, o, Utf8.lead(o), nd)
    case Utf8.Part{cp, left, +lo, +hi}:
      step_part(top, more, s, Bool.and(U32.is_le(lo, o), U32.is_le(o, hi)), cp, left, o, nd)
