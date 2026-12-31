# A bare word as the walk passes it is the word the reader reads: a number, or
# `true`, `false` and `null`.
import Base
import ezjson@1.15.0.0/src/lex.bend as Lex
import ezjson@1.15.0.0/src/octets.bend as Octets
import ezjson@1.15.0.0/src/parse.bend as Parse
import ezjson@1.15.0.0/src/read.bend as Read
import ezjson@1.15.0.0/src/utf8.bend as Utf8
import ezjson@1.15.0.0/src/value.bend as V
import ezjson@1.15.0.0/src/facts/octets.bend as Facts
import ../../facts/bools.bend as Bools
import ../../facts/text.bend as Text
import ./reader.bend as R
import ./texts.bend as T
import ./strings.bend as Str

# --- the octets of a word ---

# every octet is ASCII and a character of a word
def Wordy(octets: List<&2, U32>) -> Type:  # noqa: L001 only proofs read it
  match octets:
    case Nil{}:
      Unit
    case Con{+octet, rest}:
      {U32.is_lt(octet, 128) == True{} : Bool} & {Read.kind(octet) == Lex.COther{} : Lex.Class} & Wordy(rest)

# what stands after a word: nothing, or an octet that is no part of one
def Stops(octets: List<&2, U32>) -> Type:  # noqa: L001 only proofs read it
  match octets:
    case Nil{}:
      Unit
    case Con{+octet, _}:
      {R.delim(Read.kind(octet)) == True{} : Bool}

# a comparison that would make false true is false
def unlike(
  +octet: U32,
  +code: U32,
  -holds: U32 -> Bool,
  so: {holds(octet) == True{} : Bool},
  no: {holds(code) == False{} : Bool},
  hit: Bool,
  e: {U32.is_eq(octet, code) == hit : Bool}
) -> {U32.is_eq(octet, code) == False{} : Bool}:
  match hit:
    case False{}:
      e
    case True{}:
      Empty.absurd({U32.is_eq(octet, code) == False{} : Bool}, Bools.impossible(
        Equal.trans(Bool, False{}, holds(octet), True{},
          %Equal.sym(U32, octet, code, Text.number_equal(octet, code, e)) : {False{} == holds(_) : Bool}
          Equal.sym(Bool, holds(code), False{}, no),
          so)))

# what an octet is when none of the twelve characters the reader knows
def other(  # noqa: L001,S009,S010 only proofs read it
  +oc: U32,
  e1: {U32.is_eq(oc, 91) == False{} : Bool},
  e2: {U32.is_eq(oc, 93) == False{} : Bool},
  e3: {U32.is_eq(oc, 123) == False{} : Bool},
  e4: {U32.is_eq(oc, 125) == False{} : Bool},
  e5: {U32.is_eq(oc, 58) == False{} : Bool},
  e6: {U32.is_eq(oc, 44) == False{} : Bool},
  e7: {U32.is_eq(oc, 34) == False{} : Bool},
  e8: {U32.is_eq(oc, 92) == False{} : Bool}
) -> @e9: {U32.is_eq(oc, 32) == False{} : Bool} -> @e10: {U32.is_eq(oc, 10) == False{} : Bool} ->
    @e11: {U32.is_eq(oc, 13) == False{} : Bool} -> @e12: {U32.is_eq(oc, 9) == False{} : Bool} ->
    {Read.kind(oc) == Lex.COther{} : Lex.Class}:
  e9 => e10 => e11 => e12 =>
    %Equal.sym(Bool, U32.is_eq(oc, 91), False{}, e1) :
      {Read.kind.at(_, U32.is_eq(oc, 93), U32.is_eq(oc, 123), U32.is_eq(oc, 125), U32.is_eq(oc, 58), U32.is_eq(oc, 44),
        Read.kind.other(U32.is_eq(oc, 34), U32.is_eq(oc, 92), U32.is_eq(oc, 32), U32.is_eq(oc, 10), U32.is_eq(oc, 13),
          U32.is_eq(oc, 9))) == Lex.COther{} : Lex.Class}
    %Equal.sym(Bool, U32.is_eq(oc, 93), False{}, e2) :
      {Read.kind.at(False{}, _, U32.is_eq(oc, 123), U32.is_eq(oc, 125), U32.is_eq(oc, 58), U32.is_eq(oc, 44),
        Read.kind.other(U32.is_eq(oc, 34), U32.is_eq(oc, 92), U32.is_eq(oc, 32), U32.is_eq(oc, 10), U32.is_eq(oc, 13),
          U32.is_eq(oc, 9))) == Lex.COther{} : Lex.Class}
    %Equal.sym(Bool, U32.is_eq(oc, 123), False{}, e3) :
      {Read.kind.at(False{}, False{}, _, U32.is_eq(oc, 125), U32.is_eq(oc, 58), U32.is_eq(oc, 44),
        Read.kind.other(U32.is_eq(oc, 34), U32.is_eq(oc, 92), U32.is_eq(oc, 32), U32.is_eq(oc, 10), U32.is_eq(oc, 13),
          U32.is_eq(oc, 9))) == Lex.COther{} : Lex.Class}
    %Equal.sym(Bool, U32.is_eq(oc, 125), False{}, e4) :
      {Read.kind.at(False{}, False{}, False{}, _, U32.is_eq(oc, 58), U32.is_eq(oc, 44),
        Read.kind.other(U32.is_eq(oc, 34), U32.is_eq(oc, 92), U32.is_eq(oc, 32), U32.is_eq(oc, 10), U32.is_eq(oc, 13),
          U32.is_eq(oc, 9))) == Lex.COther{} : Lex.Class}
    %Equal.sym(Bool, U32.is_eq(oc, 58), False{}, e5) :
      {Read.kind.at(False{}, False{}, False{}, False{}, _, U32.is_eq(oc, 44),
        Read.kind.other(U32.is_eq(oc, 34), U32.is_eq(oc, 92), U32.is_eq(oc, 32), U32.is_eq(oc, 10), U32.is_eq(oc, 13),
          U32.is_eq(oc, 9))) == Lex.COther{} : Lex.Class}
    %Equal.sym(Bool, U32.is_eq(oc, 44), False{}, e6) :
      {Read.kind.at(False{}, False{}, False{}, False{}, False{}, _,
        Read.kind.other(U32.is_eq(oc, 34), U32.is_eq(oc, 92), U32.is_eq(oc, 32), U32.is_eq(oc, 10), U32.is_eq(oc, 13),
          U32.is_eq(oc, 9))) == Lex.COther{} : Lex.Class}
    %Equal.sym(Bool, U32.is_eq(oc, 34), False{}, e7) :
      {Read.kind.other(_, U32.is_eq(oc, 92), U32.is_eq(oc, 32), U32.is_eq(oc, 10), U32.is_eq(oc, 13),
        U32.is_eq(oc, 9)) == Lex.COther{} : Lex.Class}
    %Equal.sym(Bool, U32.is_eq(oc, 92), False{}, e8) :
      {Read.kind.other(False{}, _, U32.is_eq(oc, 32), U32.is_eq(oc, 10), U32.is_eq(oc, 13), U32.is_eq(oc, 9))
        == Lex.COther{} : Lex.Class}
    %Equal.sym(Bool, U32.is_eq(oc, 32), False{}, e9) :
      {Read.kind.other(False{}, False{}, _, U32.is_eq(oc, 10), U32.is_eq(oc, 13), U32.is_eq(oc, 9))
        == Lex.COther{} : Lex.Class}
    %Equal.sym(Bool, U32.is_eq(oc, 10), False{}, e10) :
      {Read.kind.other(False{}, False{}, False{}, _, U32.is_eq(oc, 13), U32.is_eq(oc, 9)) == Lex.COther{}
        : Lex.Class}
    %Equal.sym(Bool, U32.is_eq(oc, 13), False{}, e11) :
      {Read.kind.other(False{}, False{}, False{}, False{}, _, U32.is_eq(oc, 9)) == Lex.COther{} : Lex.Class}
    %Equal.sym(Bool, U32.is_eq(oc, 9), False{}, e12) :
      {Read.kind.other(False{}, False{}, False{}, False{}, False{}, _) == Lex.COther{} : Lex.Class}
    {==}

# an octet that something holds of, which none of the reader's characters does,
# is a character of a word
def wordy(  # noqa: L001,S009 only proofs read it
  +oc: U32,
  -holds: U32 -> Bool,
  +so: {holds(oc) == True{} : Bool},
  n1: {holds(91) == False{} : Bool},
  n2: {holds(93) == False{} : Bool},
  n3: {holds(123) == False{} : Bool},
  n4: {holds(125) == False{} : Bool},
  n5: {holds(58) == False{} : Bool},
  n6: {holds(44) == False{} : Bool}
) -> @n7: {holds(34) == False{} : Bool} -> @n8: {holds(92) == False{} : Bool} ->
    @n9: {holds(32) == False{} : Bool} -> @n10: {holds(10) == False{} : Bool} ->
    @n11: {holds(13) == False{} : Bool} -> @n12: {holds(9) == False{} : Bool} ->
    {Read.kind(oc) == Lex.COther{} : Lex.Class}:
  n7 => n8 => n9 => n10 => n11 => n12 =>
    other(oc, unlike(oc, 91, holds, so, n1, U32.is_eq(oc, 91), {==}),
      unlike(oc, 93, holds, so, n2, U32.is_eq(oc, 93), {==}),
      unlike(oc, 123, holds, so, n3, U32.is_eq(oc, 123), {==}),
      unlike(oc, 125, holds, so, n4, U32.is_eq(oc, 125), {==}),
      unlike(oc, 58, holds, so, n5, U32.is_eq(oc, 58), {==}),
      unlike(oc, 44, holds, so, n6, U32.is_eq(oc, 44), {==}),
      unlike(oc, 34, holds, so, n7, U32.is_eq(oc, 34), {==}),
      unlike(oc, 92, holds, so, n8, U32.is_eq(oc, 92), {==}),
      unlike(oc, 32, holds, so, n9, U32.is_eq(oc, 32), {==}),
      unlike(oc, 10, holds, so, n10, U32.is_eq(oc, 10), {==}),
      unlike(oc, 13, holds, so, n11, U32.is_eq(oc, 13), {==}),
      unlike(oc, 9, holds, so, n12, U32.is_eq(oc, 9), {==}))

# --- the reader over a word ---

# the reader inside a word takes its characters
def word_run(
  +octets: List<&2, U32>,
  wordy: Wordy(octets),
  +rest: List<&2, U32>,
  +buf: List<&2, Char>,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>
) -> {R.over(Read.Read{Lex.Word{}, buf, top, more}, List.append(&2, U32, octets, rest)) ==
  R.over(Read.Read{Lex.Word{}, Octets.onto(Utf8.text(octets), buf), top, more}, rest) : Maybe<&2,
    V.Json>}:
  match octets:
    case Nil{}:
      {==}
    case Con{+o, +others}:
      (+ascii, p1) = wordy
      (kind, wordy) = p1
      +next = List.append(&2, U32, others, rest)
      %Equal.sym(Maybe<&2, V.Json>, R.over(Read.Read{Lex.Word{}, buf, top, more}, o <> next),
          R.over(Read.feed(Chr{o}, Read.Read{Lex.Word{}, buf, top, more}), next),
          R.over_ascii(Read.Read{Lex.Word{}, buf, top, more}, o, next, ascii)) :
        {_ == R.over(Read.Read{Lex.Word{}, Octets.onto(Utf8.text(o <> others), buf), top, more}, rest)
          : Maybe<&2, V.Json>}
      %Equal.sym(Lex.Class, Read.kind(o), Lex.COther{}, kind) :
        {R.over(Read.in_word(_, Chr{o}, buf, top, more), next) ==
          R.over(Read.Read{Lex.Word{}, Octets.onto(Utf8.text(o <> others), buf), top, more}, rest)
          : Maybe<&2, V.Json>}
      %Equal.sym(String, Utf8.text(o <> others), SCon{Chr{o}, Utf8.text(others)},
          Facts.text_ascii(o, others, Equal.sym(Bool, U32.is_lt(o, 128), True{}, ascii))) :
        {R.over(Read.Read{Lex.Word{}, Chr{o} <> buf, top, more}, next) ==
          R.over(Read.Read{Lex.Word{}, Octets.onto(_, buf), top, more}, rest) : Maybe<&2, V.Json>}
      word_run(others, wordy, rest, Chr{o} <> buf, top, more)

# a word from between tokens: its first character opens it
def word_open(
  +o: U32,
  +others: List<&2, U32>,
  wordy: Wordy(o <> others),
  +rest: List<&2, U32>,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>
) -> {R.over(Read.idle(top, more), o <> List.append(&2, U32, others, rest)) ==
  R.over(Read.Read{Lex.Word{}, Octets.onto(Utf8.text(o <> others), []), top, more}, rest) : Maybe<&2,
    V.Json>}:
  (+ascii, p1) = wordy
  (kind, wordy) = p1
  +next = List.append(&2, U32, others, rest)
  %Equal.sym(Maybe<&2, V.Json>, R.over(Read.idle(top, more), o <> next),
      R.over(Read.feed(Chr{o}, Read.idle(top, more)), next), R.over_ascii(Read.idle(top, more), o, next, ascii)) :
    {_ == R.over(Read.Read{Lex.Word{}, Octets.onto(Utf8.text(o <> others), []), top, more}, rest)
      : Maybe<&2, V.Json>}
  %Equal.sym(Lex.Class, Read.kind(o), Lex.COther{}, kind) :
    {R.over(Read.between(_, Chr{o}, top, more), next) ==
      R.over(Read.Read{Lex.Word{}, Octets.onto(Utf8.text(o <> others), []), top, more}, rest) : Maybe<&2, V.Json>}
  %Equal.sym(String, Utf8.text(o <> others), SCon{Chr{o}, Utf8.text(others)},
      Facts.text_ascii(o, others, Equal.sym(Bool, U32.is_lt(o, 128), True{}, ascii))) :
    {R.over(Read.Read{Lex.Word{}, Chr{o} <> [], top, more}, next) ==
      R.over(Read.Read{Lex.Word{}, Octets.onto(_, []), top, more}, rest) : Maybe<&2, V.Json>}
  word_run(others, wordy, rest, [Chr{o}], top, more)

# --- the end of a word ---

# a reader that a value was put into is between tokens, or has refused
def Settled(rd: Read.Read) -> Type:  # noqa: L001 only proofs read it
  {rd == Read.bad() : Read.Read} | (&top: Read.Top -> &more: List<&2, Parse.Frame> ->
    {rd == Read.idle(top, more) : Read.Read})

# one that is between tokens
def settled.idle(+top: Read.Top, +more: List<&2, Parse.Frame>) -> Settled(Read.idle(top, more)):
  Inr{(top, (more, {==}))}

# by what the value is put into
def settled(  # noqa: L001 only proofs read it
  +val: V.Json,
  top: Read.Top,
  +more: List<&2, Parse.Frame>
) -> Settled(Read.put(val, top, more)):
  match top:
    case Read.Start{}:
      settled.idle(Read.Root{val}, [])
    case Read.Root{_}:
      Inl{{==}}
    case Read.Open{Parse.FArr{items, Parse.SValue{}}}:
      settled.idle(Read.Open{Parse.FArr{V.JCons{val, items}, Parse.SComma{}}}, more)
    case Read.Open{Parse.FArr{_, Parse.SComma{}}}:
      Inl{{==}}
    case Read.Open{Parse.FArr{_, Parse.SKey{}}}:
      Inl{{==}}
    case Read.Open{Parse.FArr{_, Parse.SColon{}}}:
      Inl{{==}}
    case Read.Open{Parse.FObj{pairs, key, Parse.SValue{}}}:
      settled.idle(Read.Open{Parse.FObj{V.JPair{key, val, pairs}, "", Parse.SComma{}}}, more)
    case Read.Open{Parse.FObj{_, _, Parse.SComma{}}}:
      Inl{{==}}
    case Read.Open{Parse.FObj{_, _, Parse.SKey{}}}:
      Inl{{==}}
    case Read.Open{Parse.FObj{_, _, Parse.SColon{}}}:
      Inl{{==}}

# the character after a word acts on such a reader as on any
def after_same(
  +rd: Read.Read,
  +o: U32,
  settled: Settled(rd)
) -> {Read.after(Read.kind(o), Chr{o}, rd) == Read.feed(Chr{o}, rd) : Read.Read}:
  match settled:
    case Inl{e}:
      %Equal.sym(Read.Read, rd, Read.bad(), e) :
        {Read.after(Read.kind(o), Chr{o}, _) == Read.feed(Chr{o}, _) : Read.Read}
      %Equal.sym(Lex.Lex, Lex.step(Lex.Bad{}, Lex.classify(Chr{o}), Chr{o}, [], []), Lex.Lex{Lex.Bad{}, [], []},
          Str.lex_bad(Lex.classify(Chr{o}), Chr{o})) :
        {Read.bad() == Read.in_esc(_, Read.Start{}, []) : Read.Read}
      {==}
    case Inr{(top, (more, e))}:
      %Equal.sym(Read.Read, rd, Read.idle(top, more), e) :
        {Read.after(Read.kind(o), Chr{o}, _) == Read.feed(Chr{o}, _) : Read.Read}
      {==}

# the end of the text ends such a reader as it ends any
def finish_same(
  +rd: Read.Read,
  settled: Settled(rd)
) -> {Read.finish.word(rd) == Read.finish(rd) : Maybe<&2, V.Json>}:
  match settled:
    case Inl{e}:
      %Equal.sym(Read.Read, rd, Read.bad(), e) : {Read.finish.word(_) == Read.finish(_) : Maybe<&2, V.Json>}
      {==}
    case Inr{(top, (more, e))}:
      %Equal.sym(Read.Read, rd, Read.idle(top, more), e) :
        {Read.finish.word(_) == Read.finish(_) : Maybe<&2, V.Json>}
      {==}

# a character that is no part of a word ends the one that is open
def in_word_ends(
  cls: Lex.Class,
  +ch: Char,
  +buf: List<&2, Char>,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  hh: {R.delim(cls) == True{} : Bool}
) -> {Read.in_word(cls, ch, buf, top, more) ==
    Read.after(cls, ch, Read.put.word(Read.word(Lex.text(buf)), top, more)) : Read.Read}:
  match cls:
    case Lex.COther{}:
      Empty.absurd({Read.in_word(Lex.COther{}, ch, buf, top, more) ==
        Read.after(Lex.COther{}, ch, Read.put.word(Read.word(Lex.text(buf)), top, more)) : Read.Read},
        Bools.impossible(hh))
    case Lex.CPunct{_}:
      {==}
    case Lex.CQuote{}:
      {==}
    case Lex.CBack{}:
      {==}
    case Lex.CSpace{}:
      {==}

# the word that was read, put where the reader is
def word_put(
  +buf: List<&2, Char>,
  +val: V.Json,
  said: {Read.word(Lex.text(buf)) == Some{val} : Maybe<&2, V.Json>},
  +top: Read.Top,
  +more: List<&2, Parse.Frame>
) -> {Read.put.word(Read.word(Lex.text(buf)), top, more) == Read.put(val, top, more) : Read.Read}:
  %Equal.sym(Maybe<&2, V.Json>, Read.word(Lex.text(buf)), Some{val}, said) :
    {Read.put.word(_, top, more) == Read.put(val, top, more) : Read.Read}
  {==}

# a word that says a value, once what stands after it is no part of one
def word_end(
  +buf: List<&2, Char>,
  +val: V.Json,
  said: {Read.word(Lex.text(buf)) == Some{val} : Maybe<&2, V.Json>},
  rest: List<&2, U32>,
  stops: Stops(rest),
  +top: Read.Top,
  +more: List<&2, Parse.Frame>
) -> {R.over(Read.Read{Lex.Word{}, buf, top, more}, rest) == R.over(Read.put(val, top, more), rest)
  : Maybe<&2, V.Json>}:
  match rest:
    case Nil{}:
      +put = {Read.put(val, top, more) : Read.Read}
      +done = word_put(buf, val, said, top, more)
      %Equal.sym(Read.Read, Read.put.word(Read.word(Lex.text(buf)), top, more), put, done) :
        {Read.finish(_) == Read.finish.word(put) : Maybe<&2, V.Json>}
      Equal.sym(Maybe<&2, V.Json>, Read.finish.word(put), Read.finish(put),
        finish_same(put, settled(val, top, more)))
    case Con{+o, +others}:
      +put = {Read.put(val, top, more) : Read.Read}
      +done = word_put(buf, val, said, top, more)
      +ends = {stops : {R.delim(Read.kind(o)) == True{} : Bool}}
      +ascii = R.kind_low(o, ends)
      +word = {Read.Read{Lex.Word{}, buf, top, more} : Read.Read}
      +fed = {Equal.trans(Read.Read, Read.feed(Chr{o}, word), Read.after(Read.kind(o), Chr{o}, put),
          Read.feed(Chr{o}, put),
          Equal.trans(Read.Read, Read.feed(Chr{o}, word),
            Read.after(Read.kind(o), Chr{o}, Read.put.word(Read.word(Lex.text(buf)), top, more)),
            Read.after(Read.kind(o), Chr{o}, put),
            in_word_ends(Read.kind(o), Chr{o}, buf, top, more, ends),
            Equal.cong(Read.Read, Read.Read, rd => Read.after(Read.kind(o), Chr{o}, rd),
              Read.put.word(Read.word(Lex.text(buf)), top, more), put, done)),
          after_same(put, o, settled(val, top, more)))
        : {Read.feed(Chr{o}, word) == Read.feed(Chr{o}, put) : Read.Read}}
      Equal.trans(Maybe<&2, V.Json>, R.over(word, o <> others), R.over(Read.feed(Chr{o}, word), others),
        R.over(put, o <> others), R.over_ascii(word, o, others, ascii),
        Equal.trans(Maybe<&2, V.Json>, R.over(Read.feed(Chr{o}, word), others),
          R.over(Read.feed(Chr{o}, put), others), R.over(put, o <> others),
          Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, others), Read.feed(Chr{o}, word),
            Read.feed(Chr{o}, put), fed),
          Equal.sym(Maybe<&2, V.Json>, R.over(put, o <> others), R.over(Read.feed(Chr{o}, put), others),
            R.over_ascii(put, o, others, ascii))))
