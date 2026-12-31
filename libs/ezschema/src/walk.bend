# A value read straight from the octets of a JSON text, with no JSON value made
# on the way. It takes what fits as it is and is written the common way; None
# says nothing about the text, and what it doesn't take is left to the reading
# of the parsed value (laws/WalkedIsReading.bend).
#
# It tells characters apart as ezjson's reader does (`Read.kind`, and inside a
# text `Octets.run.str`), so a proof follows the reader step for step.
import Base
import ezjson@1.15.0.0/src/lex.bend as Lex
import ezjson@1.15.0.0/src/read.bend as Read
import ezjson@1.15.0.0/src/octets.bend as Octets
import ezjson@1.15.0.0/src/utf8.bend as Utf8
import ezjson@1.15.0.0/src/value.bend as Value
import ./number.bend as N
import ./form.bend as Form
import ./shape.bend as S
import ./declared.bend as Declared
import ./quick.bend as Quick

# --- where the reading stands ---

# the octets left and the place of the next one
type Cur is Type:
  Cur{words: Array<U32>, left: Nat, at: U32}

# an octet, and where it stands
type Seen is Type:
  Seen{words: Array<U32>, left: Nat, at: U32, octet: U32}

# what was read, when something was, and where the reading stands after it
type Out<-A: Data> is Type:
  Out{st: Cur, got: Maybe<&2, A>}

# a place, and whether what was asked for stood before it
type Past is Type:
  Past{st: Cur, ok: Bool}

# the octet at a place, as read from the words
def seen.of(got: Array<U32> & U32, left: Nat, at: U32) -> Seen:
  (words, octet) = got
  Seen{words, left, at, octet}

# the octet that stands at a place; 0, which no JSON has, past the end
def look.in(left: Nat, words: Array<U32>, +at: U32) -> Seen:
  match left:
    case 0n:
      Seen{words, 0n, at, 0}
    case 1n+left:
      seen.of(Octets.peek(words, at), 1n+left, at)

# the octet where the reading stands
def look(st: Cur) -> Seen:
  match st:
    case Cur{words, left, at}:
      look.in(left, words, at)

# past the next octet
def step(left: Nat, words: Array<U32>, at: U32) -> Cur:
  match left:
    case 0n:
      Cur{words, 0n, at}
    case 1n+left:
      Cur{words, left, U32.add(at, 1)}

# whether an octet is a blank between tokens
def blank(cls: Lex.Class) -> Bool:
  match cls:
    case Lex.CSpace{}:
      True{}
    case _:
      False{}

# an octet, and whether it is a blank
type Mark is Type:
  Mark{words: Array<U32>, octet: U32, on: Bool}

# whether the octet at a place is a blank
def mark.blank(got: Array<U32> & U32) -> Mark:
  (words, +octet) = got
  Mark{words, octet, blank(Read.kind(octet))}

# past the blanks
def blanks.go(left: Nat, mark: Mark, +at: U32) -> Seen:
  match left mark:
    case 0n Mark{words, _, _}:
      Seen{words, 0n, at, 0}
    case 1n+left Mark{words, octet, False{}}:
      Seen{words, 1n+left, at, octet}
    case 1n+left Mark{words, _, True{}}:
      blanks.go(left, mark.blank(Octets.peek(words, U32.add(at, 1))), U32.add(at, 1))

# the octet after the blanks from here
def next(st: Cur) -> Seen:
  match st:
    case Cur{words, left, +at}:
      blanks.go(left, mark.blank(Octets.peek(words, at)), at)

# --- tokens ---

# the bracket, comma, colon or quote an octet is, by number; 0 for what is none
def punct(cls: Lex.Class) -> U32:
  match cls:
    case Lex.CPunct{Lex.TOpenArr{}}:
      1
    case Lex.CPunct{Lex.TCloseArr{}}:
      2
    case Lex.CPunct{Lex.TOpenObj{}}:
      3
    case Lex.CPunct{Lex.TCloseObj{}}:
      4
    case Lex.CPunct{Lex.TColon{}}:
      5
    case Lex.CPunct{Lex.TComma{}}:
      6
    case Lex.CQuote{}:
      7
    case _:
      0

# past an octet, when it is the one asked for
def pass.on(same: Bool, left: Nat, words: Array<U32>, at: U32) -> Past:
  match same:
    case True{}:
      Past{step(left, words, at), True{}}
    case False{}:
      Past{Cur{words, left, at}, False{}}

# past the octet seen, when it is this punctuation
def token.on(seen: Seen, want: U32) -> Past:
  match seen:
    case Seen{words, left, at, octet}:
      pass.on(U32.is_eq(punct(Read.kind(octet)), want), left, words, at)

# past the next token after the blanks, when it is this punctuation
def token(st: Cur, want: U32) -> Past:
  token.on(next(st), want)

# whether an octet is a character of a text that stands for itself
def plain(+octet: U32) -> Bool:
  Octets.plain(U32.is_eq(octet, 34), U32.is_eq(octet, 92), U32.is_lt(octet, 32), U32.is_lt(octet, 128))

# whether the characters of a word stand here, each an octet that is its own
def lit.go(want: String, seen: Seen, ok: Bool) -> Past:
  match want seen:
    case SNil{} Seen{words, left, at, _}:
      Past{Cur{words, left, at}, ok}
    case SCon{Chr{code}, want} Seen{words, left, at, +octet}:
      lit.go(want, look(step(left, words, at)), Bool.and(ok, Bool.and(U32.is_eq(octet, code), plain(octet))))

# past a word's characters, when they stand here
def lit(want: String, st: Cur) -> Past:
  lit.go(want, look(st), True{})

# --- texts ---

# the text that was copied, and where the reading stands after it
def text.copy(got: Array<U32> & String, left: Nat, at: U32) -> Out<String>:
  (words, txt) = got
  Out{Cur{words, left, at}, Some{txt}}

# --- texts that are not plain ASCII ---
# NOT PROVEN. A text with an escape or an octet above 127 is read on as ezjson
# reads it: its decoder and its reader, octet by octet, until the reader is out
# of the text

# whether the reader is still inside a text
def inside(mode: Lex.Mode) -> Bool:
  match mode:
    case Lex.Idle{}:
      False{}
    case Lex.Bad{}:
      False{}
    case Lex.Word{}:
      False{}
    case _:
      True{}

# where the reader stands in a text, and whether it is still in it
type Turn is Type:
  Turn{words: Array<U32>, at: U32, utf: Utf8.Utf, rd: Read.Read, on: Bool}

# in the middle of a character the text goes on
def going(utf: Utf8.Utf, mode: Lex.Mode) -> Bool:
  match utf:
    case Utf8.Whole{}:
      inside(mode)
    case _:
      True{}

# what an octet left
def turn(here: Octets.Here) -> Turn:
  match here:
    case Octets.Here{words, _, at, +utf, Read.Read{+mode, buf, top, more}}:
      Turn{words, at, utf, Read.Read{mode, buf, top, more}, going(utf, mode)}

# the text the reader finished with, when it did
def slow.said(value: Maybe<&2, Value.Json>, words: Array<U32>, left: Nat, at: U32) -> Out<String>:
  match value:
    case Some{Value.JStr{txt}}:
      Out{Cur{words, left, at}, Some{txt}}
    case _:
      Out{Cur{words, left, at}, None{}}

# the octets from here, until the reader is out of the text
def slow.go(left: Nat, turned: Turn) -> Out<String>:
  match left turned:
    case left Turn{words, at, _, rd, False{}}:
      slow.said(Read.finish(rd), words, left, at)
    case 0n Turn{words, at, _, _, True{}}:
      Out{Cur{words, 0n, at}, None{}}
    case 1n+(+left) Turn{words, +at, utf, rd, True{}}:
      slow.go(left, turn(Octets.one(Octets.peek(words, at), left, at, utf, rd)))

# from the octet that ended a run of plain ones, with what the run held
def slow(got: Array<U32> & String, left: Nat, at: U32) -> Out<String>:
  (words, txt) = got
  slow.go(left, Turn{words, at, Utf8.Whole{}, Read.Read{Lex.Str{}, Octets.onto(txt, []), Read.Start{}, []}, True{}})

# --- the end of a run ---

# the text of a run that a quote ended, and past the quote; else read on
def text.at(quote: Bool, count: Nat, words: Array<U32>, left: Nat, +at: U32) -> Out<String>:
  match quote:
    case True{}:
      text.copy(Octets.copy(count, words, at), left, U32.add(at, 1))
    case False{}:
      slow(Octets.copy(count, words, at), 1n+left, at)

# the text that a run of plain octets starts
def text.ran(ran: Octets.Ran) -> Out<String>:
  match ran:
    case Octets.Ran{words, 0n, at, _, _}:
      Out{Cur{words, 0n, at}, None{}}
    case Octets.Ran{words, 1n+left, +at, count, octet}:
      text.at(U32.is_eq(octet, 34), count, words, left, at)

# the text that starts here, after its quote
def text.of(st: Cur) -> Out<String>:
  match st:
    case Cur{words, left, +at}:
      text.ran(Octets.run.str(left, Octets.mark.str(Octets.peek(words, at)), at, 0n))

# a text, when its quote was passed
def text.open(past: Past) -> Out<String>:
  match past:
    case Past{st, True{}}:
      text.of(st)
    case Past{st, False{}}:
      Out{st, None{}}

# a text
def text(st: Cur) -> Out<String>:
  text.open(token(st, 7))

# --- numbers ---

# the digits from here, as number.bend counts them
type Digs is Type:
  Digs{st: Cur, ok: Bool, size: N.Size}

# an octet, and whether it is a digit
type Digit is Type:
  Digit{words: Array<U32>, value: U32, on: Bool}

# an ASCII octet that is so
def ascii(octet: U32, so: Bool) -> Bool:
  Bool.and(U32.is_lt(octet, 128), so)

# whether the octet at a place is a digit, as number.bend asks it and as
# ezjson's check of a number's text does
def mark.digit(got: Array<U32> & U32) -> Digit:
  (words, +octet) = got
  +value = U32.sub(octet, 48)
  Digit{words, value, ascii(octet, Bool.and(U32.is_lt(value, 10), Value.num.ok.digit(octet)))}

# whether the octet at a place starts a number that isn't 0
def mark.lead(got: Array<U32> & U32) -> Digit:
  (words, +octet) = got
  +value = U32.sub(octet, 48)
  Digit{words, value, ascii(octet, Bool.and(U32.is_lt(value, 10), Value.num.ok.lead(octet)))}

# the digits from a place, after those read so far
def digits.go(left: Nat, mark: Digit, +at: U32, some: Bool, acc: N.Size) -> Digs:
  match left mark:
    case 0n Digit{words, _, _}:
      Digs{Cur{words, 0n, at}, some, acc}
    case 1n+left Digit{words, _, False{}}:
      Digs{Cur{words, 1n+left, at}, some, acc}
    case 1n+left Digit{words, value, True{}}:
      digits.go(left, mark.digit(Octets.peek(words, U32.add(at, 1))), U32.add(at, 1), True{},
        N.more(acc, U32.to_nat(value)))

# a number that starts with 0 is that digit alone
def digits.on(zero: Bool, seen: Seen) -> Digs:
  match zero seen:
    case True{} Seen{words, left, at, _}:
      Digs{step(left, words, at), True{}, N.Size{0}}
    case False{} Seen{words, left, +at, _}:
      digits.go(left, mark.lead(Octets.peek(words, at)), at, False{}, N.Size{0})

# the digits that stand here
def digits(seen: Seen) -> Digs:
  match seen:
    case Seen{words, left, at, +octet}:
      digits.on(U32.is_eq(octet, 48), Seen{words, left, at, octet})

# a value, when there was one to read
def keep(-A: Data, ok: Bool, st: Cur, value: Maybe<&2, A>) -> Out<A>:
  match ok:
    case True{}:
      Out{st, value}
    case False{}:
      Out{st, None{}}

# a whole number from its digits
def whole(low: U32, high: Maybe<&2, U32>, digs: Digs) -> Out<U32>:
  match digs:
    case Digs{st, ok, size}:
      keep(U32, ok, st, Quick.whole.of(low, high, N.count.of(size, False{})))

# a signed number from its digits and whether a minus stood before them
def signed.of(below: Bool, low: Maybe<&2, N.Int>, high: Maybe<&2, N.Int>, digs: Digs) -> Out<N.Int>:
  match digs:
    case Digs{st, ok, size}:
      keep(N.Int, ok, st, Quick.signed.of(low, high, N.count.of(size, below)))

# past a minus, when one stands here
def minus.on(below: Bool, seen: Seen) -> Seen:
  match below seen:
    case True{} Seen{words, left, at, _}:
      look(step(left, words, at))
    case False{} seen:
      seen

# a signed number that starts here
def signed(low: Maybe<&2, N.Int>, high: Maybe<&2, N.Int>, seen: Seen) -> Out<N.Int>:
  match seen:
    case Seen{words, left, at, +octet}:
      +below = U32.is_eq(octet, 45)
      signed.of(below, low, high, digits(minus.on(below, Seen{words, left, at, octet})))

# whether an octet is one a number is made of
def numeric(+c: U32) -> Bool:
  Bool.or(U32.is_lt(U32.sub(c, 48), 10), Bool.or(U32.is_eq(c, 45), Bool.or(U32.is_eq(c, 43),
    Bool.or(U32.is_eq(c, 46), Bool.or(U32.is_eq(c, 101), U32.is_eq(c, 69))))))

# whether the octet at a place is one a number is made of
def mark.num(got: Array<U32> & U32) -> Mark:
  (words, +octet) = got
  Mark{words, octet, ascii(octet, numeric(octet))}

# a number with a point or an exponent is left to the reading of its text: the
# run of octets a number is made of
def decimal.text(got: Array<U32> & String, left: Nat, at: U32) -> Out<S.Decimal>:
  (words, txt) = got
  Out{Cur{words, left, at}, Quick.decimal(Some{txt})}

# to the end of a number's octets
def decimal.go(left: Nat, mark: Mark, +at: U32, count: Nat) -> Out<S.Decimal>:
  match left mark:
    case 0n Mark{words, _, _}:
      decimal.text(Octets.copy(count, words, at), 0n, at)
    case 1n+left Mark{words, _, False{}}:
      decimal.text(Octets.copy(count, words, at), 1n+left, at)
    case 1n+left Mark{words, _, True{}}:
      decimal.go(left, mark.num(Octets.peek(words, U32.add(at, 1))), U32.add(at, 1), 1n+count)

# a number that starts here
def decimal(seen: Seen) -> Out<S.Decimal>:
  match seen:
    case Seen{words, left, +at, _}:
      decimal.go(left, mark.num(Octets.peek(words, at)), at, 0n)

# --- words ---

# true or false, when its word was passed
def flag.of(past: Past, value: Bool) -> Out<Bool>:
  match past:
    case Past{st, ok}:
      keep(Bool, ok, st, Some{value})

# the one of the two words that starts here
def flag.on(true: Bool, st: Cur) -> Out<Bool>:
  match true:
    case True{}:
      flag.of(lit("true", st), True{})
    case False{}:
      flag.of(lit("false", st), False{})

# a flag that starts here
def flag(seen: Seen) -> Out<Bool>:
  match seen:
    case Seen{words, left, at, +octet}:
      flag.on(U32.is_eq(octet, 116), Cur{words, left, at})

# no value, when `null` was passed
def null(-A: Data, past: Past) -> Out<Maybe<&2, A>>:
  match past:
    case Past{st, True{}}:
      Out{st, Some{None{}}}
    case Past{st, False{}}:
      Out{st, None{}}

# a value that may be null, and whether it starts as `null` does
type Perhaps is Type:
  Perhaps{st: Cur, null: Bool}

# whether `null` starts here
def perhaps(seen: Seen) -> Perhaps:
  match seen:
    case Seen{words, left, at, +octet}:
      Perhaps{Cur{words, left, at}, U32.is_eq(octet, 110)}

# a value as one that may be missing
def just(-A: Data, out: Out<A>) -> Out<Maybe<&2, A>>:
  match out:
    case Out{st, None{}}:
      Out{st, None{}}
    case Out{st, Some{value}}:
      Out{st, Some{Some{value}}}

# a text that is one of the names
def among(names: List<&2, String>, out: Out<String>) -> Out<String>:
  match out:
    case Out{st, got}:
      Out{st, Quick.one(names, got)}

# a text that is of a form
def formed(form: Form.Form, out: Out<String>) -> Out<String>:
  match out:
    case Out{st, got}:
      Out{st, Quick.formed(form, got)}

# a text of a form, read from where it starts. It recurses, on 0 alone, so that
# the compiler keeps it out of `walk`: put in there, the reading of the text made
# every call of `walk` dearer, bounds or none
def formed.text(n: Nat, form: Form.Form, st: Cur) -> Out<String>:
  match n:
    case 0n:
      formed(form, text(st))
    case 1n+m:
      formed.text(m, form, st)

# --- arrays ---

# after a `[`: whether it was there, and whether the array ends at once
type Arr is Type:
  Arr{st: Cur, open: Bool, empty: Bool}

# an opened array, by whether a `]` was passed
def arr.empty(past: Past) -> Arr:
  match past:
    case Past{st, empty}:
      Arr{st, True{}, empty}

# whether an array that was opened is empty
def arr.first(seen: Seen) -> Arr:
  match seen:
    case Seen{words, left, at, octet}:
      arr.empty(pass.on(U32.is_eq(punct(Read.kind(octet)), 2), left, words, at))

# past a `[`, when there is one
def arr(past: Past) -> Arr:
  match past:
    case Past{st, True{}}:
      arr.first(next(st))
    case Past{st, False{}}:
      Arr{st, False{}, False{}}

# the items read, at the array's end
def items.end(-A: Data, past: Past, acc: List<&2, A>) -> Out<List<&2, A>>:
  match past:
    case Past{st, True{}}:
      Out{st, Some{List.reverse(&2, A, acc)}}
    case Past{st, False{}}:
      Out{st, None{}}

# --- records ---

# where the next member is: after its name and colon when it has this name,
# else where the reading stood
type Try is Type:
  Try{st: Cur, hit: Bool}

# after the name's colon, or back where the member started
def try.back(ok: Bool, st: Cur, left: Nat, at: U32) -> Try:
  match ok st:
    case True{} st:
      Try{st, True{}}
    case False{} Cur{words, _, _}:
      Try{Cur{words, left, at}, False{}}

# the colon after a name
def try.colon(past: Past, left: Nat, at: U32) -> Try:
  match past:
    case Past{st, ok}:
      try.back(ok, st, left, at)

# the closing quote, right after the name
def try.quote(ok: Bool, st: Cur, left: Nat, at: U32) -> Try:
  match ok:
    case True{}:
      try.colon(token(st, 5), left, at)
    case False{}:
      try.back(False{}, st, left, at)

# whether the name ends here
def try.close(seen: Seen, ok: Bool, left: Nat, at: U32) -> Try:
  match seen:
    case Seen{words, more, place, +octet}:
      +same = Bool.and(ok, U32.is_eq(octet, 34))
      try.quote(same, step(more, words, place), left, at)

# what follows the name
def try.lit(past: Past, left: Nat, at: U32) -> Try:
  match past:
    case Past{st, ok}:
      try.close(look(st), ok, left, at)

# the name, after the member's quote
def try.name(past: Past, name: String, left: Nat, at: U32) -> Try:
  match past:
    case Past{st, True{}}:
      try.lit(lit(name, st), left, at)
    case Past{st, False{}}:
      try.back(False{}, st, left, at)

# the quote of a member, after the comma that a later member needs
def try.sep(past: Past, name: String, left: Nat, at: U32) -> Try:
  match past:
    case Past{st, True{}}:
      try.name(token(st, 7), name, left, at)
    case Past{st, False{}}:
      try.back(False{}, st, left, at)

# past the member's name and colon, when the next member has this name
def try.member(first: Bool, name: String, st: Cur) -> Try:
  match first st:
    case True{} Cur{words, +left, +at}:
      try.name(token(Cur{words, left, at}, 7), name, left, at)
    case False{} Cur{words, +left, +at}:
      try.sep(token(Cur{words, left, at}, 6), name, left, at)

# --- members that no field names ---
# A record that stands in another ignores them, as the reading of the parsed
# value does. The name is read as a text, so an escaped spelling of a field's
# name is one; the value is run through ezjson's reader and dropped

# whether the reader has a whole value, has refused, or wants more
type Stand is Data:
  SFull{}
  SDead{}
  SWord{}
  SMore{}

# where a reader that was given one value stands. A word ends by itself only
# outside every bracket: inside one, the octet that ends it is the reader's
def stand.of(rd: Read.Read) -> Stand:
  match rd:
    case Read.Read{Lex.Idle{}, _, Read.Root{_}, _}:
      SFull{}
    case Read.Read{Lex.Bad{}, _, _, _}:
      SDead{}
    case Read.Read{Lex.Word{}, _, Read.Start{}, _}:
      SWord{}
    case _:
      SMore{}

# in the middle of a character there is more to come, inside a text; outside
# one no character that takes more than an octet is JSON
def stand.part(rd: Read.Read) -> Stand:
  match rd:
    case Read.Read{Lex.Idle{}, _, _, _}:
      SDead{}
    case Read.Read{Lex.Word{}, _, _, _}:
      SDead{}
    case _:
      SMore{}

# where a reader stands, by whether it is between characters
def stand(utf: Utf8.Utf, rd: Read.Read) -> Stand:
  match utf:
    case Utf8.Whole{}:
      stand.of(rd)
    case _:
      stand.part(rd)

# where the reader stands in a value that is skipped
type Skip is Type:
  Skip{words: Array<U32>, at: U32, utf: Utf8.Utf, rd: Read.Read, stand: Stand}

# what an octet left
def skip.turn(here: Octets.Here) -> Skip:
  match here:
    case Octets.Here{words, _, at, +utf, Read.Read{+mode, +buf, +top, +more}}:
      Skip{words, at, utf, Read.Read{mode, buf, top, more}, stand(utf, Read.Read{mode, buf, top, more})}

# whether an octet ends a word: the decoder between characters, and the octet
# no character of a word
def ends(utf: Utf8.Utf, cls: Lex.Class) -> Bool:
  match utf cls:
    case Utf8.Whole{} Lex.COther{}:
      False{}
    case Utf8.Whole{} _:
      True{}
    case _ _:
      False{}

# whether the reader finishes with a value
def finishes(value: Maybe<&2, Value.Json>) -> Bool:
  match value:
    case Some{_}:
      True{}
    case None{}:
      False{}

# a skipped value that is over, or goes on
type Ended is Type:
  Ended{past: Past}
  Going{skip: Skip}

# the next octet of a word, and whether the word ended before it
type Ending is Type:
  Ending{words: Array<U32>, octet: U32, ended: Bool}

# the octet at a place, after a word so far
def ending(got: Array<U32> & U32, utf: Utf8.Utf) -> Ending:
  (words, +octet) = got
  Ending{words, octet, ends(utf, Read.kind(octet))}

# in a word: the value is over when an octet ends it, else the word goes on
def skip.ending(ending: Ending, left: Nat, +at: U32, utf: Utf8.Utf, +rd: Read.Read) -> Ended:
  match ending:
    case Ending{words, _, True{}}:
      Ended{Past{Cur{words, 1n+left, at}, finishes(Read.finish.word(rd))}}
    case Ending{words, octet, False{}}:
      Going{skip.turn(Octets.one((words, octet), left, at, utf, rd))}

# the octets of one value, given to the reader
def skip.go(left: Nat, ended: Ended) -> Past:
  match left ended:
    case _ Ended{past}:
      past
    case left Going{Skip{words, at, _, _, SFull{}}}:
      Past{Cur{words, left, at}, True{}}
    case left Going{Skip{words, at, _, _, SDead{}}}:
      Past{Cur{words, left, at}, False{}}
    case 0n Going{Skip{words, at, Utf8.Whole{}, rd, _}}:
      Past{Cur{words, 0n, at}, finishes(Read.finish.word(rd))}
    case 0n Going{Skip{words, at, _, _, _}}:
      Past{Cur{words, 0n, at}, False{}}
    case 1n+(+left) Going{Skip{words, +at, +utf, rd, SWord{}}}:
      skip.go(left, skip.ending(ending(Octets.peek(words, at), utf), left, at, utf, rd))
    case 1n+(+left) Going{Skip{words, +at, utf, rd, SMore{}}}:
      skip.go(left, Going{skip.turn(Octets.one(Octets.peek(words, at), left, at, utf, rd))})

# past one value of any kind
def skip.value(st: Cur) -> Past:
  match st:
    case Cur{words, left, at}:
      skip.go(left, Going{Skip{words, at, Utf8.Whole{}, Read.Read{Lex.Idle{}, [], Read.Start{}, []}, SMore{}}})

# a member that was skipped, or where the reading stood
type Skipped is Type:
  Skipped{st: Cur, ok: Bool}

# back where the member started
def skip.back(st: Cur, left: Nat, at: U32) -> Skipped:
  match st:
    case Cur{words, _, _}:
      Skipped{Cur{words, left, at}, False{}}

# after the value
def skip.done(past: Past, left: Nat, at: U32) -> Skipped:
  match past:
    case Past{st, True{}}:
      Skipped{st, True{}}
    case Past{st, False{}}:
      skip.back(st, left, at)

# the value, after the colon
def skip.colon(past: Past, left: Nat, at: U32) -> Skipped:
  match past:
    case Past{st, True{}}:
      skip.done(skip.value(st), left, at)
    case Past{st, False{}}:
      skip.back(st, left, at)

# a member of a field's name is not skipped
def skip.known(known: Bool, st: Cur, left: Nat, at: U32) -> Skipped:
  match known:
    case True{}:
      skip.back(st, left, at)
    case False{}:
      skip.colon(token(st, 5), left, at)

# after the name
def skip.key(out: Out<String>, names: List<&2, String>, left: Nat, at: U32) -> Skipped:
  match out:
    case Out{st, Some{key}}:
      skip.known(Declared.has(key, names), st, left, at)
    case Out{st, None{}}:
      skip.back(st, left, at)

# the name, after the comma that a later member needs
def skip.name(past: Past, names: List<&2, String>, left: Nat, at: U32) -> Skipped:
  match past:
    case Past{st, True{}}:
      skip.key(text(st), names, left, at)
    case Past{st, False{}}:
      skip.back(st, left, at)

# past the comma that a later member needs
def skip.sep(first: Bool, st: Cur) -> Past:
  match first:
    case True{}:
      Past{st, True{}}
    case False{}:
      token(st, 6)

# past the next member, when no field has its name; only where `skips`
def skip.member(skips: Bool, record: S.Shape, first: Bool, st: Cur) -> Skipped:
  match skips st:
    case False{} st:
      Skipped{st, False{}}
    case True{} Cur{words, +left, +at}:
      skip.name(skip.sep(first, Cur{words, left, at}), Declared.names(record), left, at)

# a field's value before the fields after it
def pair(-A: Data, -B: Data, value: A, out: Out<B>) -> Out<Sigma<&2, &2, A, _ => B>>:
  match out:
    case Out{st, None{}}:
      Out{st, None{}}
    case Out{st, Some{more}}:
      Out{st, Some{(value, more)}}

# --- members in another order ---
# When the next member is neither the next field's nor one that is skipped, the
# fields left are read as their members come, each into its slot

# what has been read of each field left
def Slots(shape: S.Shape) -> Data:
  match shape:
    case S.Row{_, _, presence, of, rest}:
      Sigma<&2, &2, Maybe<&2, S.Held(presence, S.Of(of))>, _ => Slots(rest)>
    case _:
      Unit

# no field read
def unread(shape: S.Shape) -> Slots(shape):
  match shape:
    case S.Row{_, _, _, _, rest}:
      (None{}, unread(rest))
    case S.Str{}:
      Unit{}
    case S.One{_}:
      Unit{}
    case S.Formed{_}:
      Unit{}
    case S.Whole{_, _}:
      Unit{}
    case S.Signed{_, _}:
      Unit{}
    case S.Dec{}:
      Unit{}
    case S.Flag{}:
      Unit{}
    case S.Many{_}:
      Unit{}
    case S.Opt{_}:
      Unit{}
    case S.Named{_, _}:
      Unit{}
    case S.Obj{}:
      Unit{}
    case S.Dict{_}:
      Unit{}
    case S.Any{}:
      Unit{}
    case S.End{}:
      Unit{}
    case S.Strict{_}:
      Unit{}

# a null that was passed, in an optional field
def cleared.null(of: S.Shape, past: Past) -> Out<Maybe<&2, S.Of(of)>>:
  match past:
    case Past{st, True{}}:
      Out{st, Some{S.unsent(of)}}
    case Past{st, False{}}:
      Out{st, None{}}

# a field that no member had
def absent(presence: S.Presence, +of: S.Shape) -> Maybe<&2, S.Held(presence, S.Of(of))>:
  match presence:
    case S.Optional{}:
      Some{None{}}
    case S.Needed{}:
      None{}
    case S.Or{+value}:
      Quick.first(S.Of(of), Quick.read.turns(of, [value], of))
    case S.Omittable{}:
      Some{None{}}

# a field's value, as read or as what stands for none
def filled(
  presence: S.Presence,
  +of: S.Shape,
  slot: Maybe<&2, S.Held(presence, S.Of(of))>
) -> Maybe<&2, S.Held(presence, S.Of(of))>:
  match slot:
    case Some{value}:
      Some{value}
    case None{}:
      absent(presence, of)

# a value before the others, when both are there
def both(
  -A: Data,
  -B: Data,
  value: Maybe<&2, A>,
  more: Maybe<&2, B>
) ->
  Maybe<&2, Sigma<&2, &2, A, _ => B>>:
  match value more:
    case Some{value} Some{more}:
      Some{(value, more)}
    case _ _:
      None{}

# the fields' values, once the object ended
def finish(shape: S.Shape, slots: Slots(shape)) -> Maybe<&2, S.Of(shape)>:
  match shape slots:
    case S.Row{_, _, presence, +of, rest} Tuple{slot, others}:
      both(S.Held(presence, S.Of(of)), S.Of(rest), filled(presence, of, slot), finish(rest, others))
    case S.End{} _:
      Some{Unit{}}
    case S.Str{} _:
      None{}
    case S.One{_} _:
      None{}
    case S.Formed{_} _:
      None{}
    case S.Whole{_, _} _:
      None{}
    case S.Signed{_, _} _:
      None{}
    case S.Dec{} _:
      None{}
    case S.Flag{} _:
      None{}
    case S.Many{_} _:
      None{}
    case S.Opt{_} _:
      None{}
    case S.Named{_, _} _:
      None{}
    case S.Obj{} _:
      None{}
    case S.Dict{_} _:
      None{}
    case S.Any{} _:
      None{}
    case S.Strict{_} _:
      None{}

# failed at a member's name, which another order may explain: marked where the
# next octet's place would be, which nothing reads after a failure
def strayed(-A: Data, st: Cur) -> Out<A>:
  match st:
    case Cur{words, left, _}:
      Out{Cur{words, left, 4294967295}, None{}}

# a slot that was filled now, before those of the fields after it
def stored(-A: Data, -B: Data, out: Out<A>, others: B) -> Out<Sigma<&2, &2, Maybe<&2, A>, _ => B>>:
  match out:
    case Out{st, None{}}:
      Out{st, None{}}
    case Out{st, Some{value}}:
      Out{st, Some{(Some{value}, others)}}

# a slot filled before, before those of the fields after it
def stored.kept(
  -A: Data,
  -B: Data,
  value: A,
  out: Out<B>
) ->
  Out<Sigma<&2, &2, Maybe<&2, A>, _ => B>>:
  match out:
    case Out{st, None{}}:
      Out{st, None{}}
    case Out{st, Some{more}}:
      Out{st, Some{(Some{value}, more)}}

# past the quote, after the comma
def member.quote(past: Past) -> Past:
  match past:
    case Past{st, True{}}:
      token(st, 7)
    case Past{st, False{}}:
      Past{st, False{}}

# past the quote of a member, after the comma that a later one needs
def member.open(first: Bool, st: Cur) -> Past:
  match first st:
    case True{} st:
      token(st, 7)
    case False{} st:
      member.quote(token(st, 6))

# the name and colon, after the quote
def slot.try(past: Past, name: String) -> Try:
  match past:
    case Past{Cur{words, +left, +at}, ok}:
      try.name(Past{Cur{words, left, at}, ok}, name, left, at)

# --- whether a record may be read again ---

# where a scan of a record's octets stands: between members, in an object
# among them, in a text in either, past a backslash there, or in an object
# that is in one of those objects
type Nest is Data:
  Flat{}
  Inner{}
  Quoted{inner: Bool}
  Escaped{inner: Bool}
  Deeper{}

# past one more octet: a quote is 34, a backslash 92, braces 123 and 125
def nest(state: Nest, +octet: U32) -> Nest:
  match state:
    case Flat{}:
      Bool.pick(Nest, U32.is_eq(octet, 34), Quoted{False{}}, Bool.pick(Nest, U32.is_eq(octet, 123), Inner{}, Flat{}))
    case Inner{}:
      Bool.pick(Nest, U32.is_eq(octet, 34), Quoted{True{}},
        Bool.pick(Nest, U32.is_eq(octet, 123), Deeper{}, Bool.pick(Nest, U32.is_eq(octet, 125), Flat{}, Inner{})))
    case Quoted{+inner}:
      Bool.pick(Nest, U32.is_eq(octet, 92), Escaped{inner},
        Bool.pick(Nest, U32.is_eq(octet, 34), Bool.pick(Nest, inner, Inner{}, Flat{}), Quoted{inner}))
    case Escaped{inner}:
      Quoted{inner}
    case Deeper{}:
      Deeper{}

# whether no object was met in an object among the members
def shallow(state: Nest) -> Bool:
  match state:
    case Deeper{}:
      False{}
    case _:
      True{}

# whether the `fuel` octets from a place hold no object in an object
def flat.go(fuel: Nat, got: Array<U32> & U32, +at: U32, state: Nest) -> Past:
  match fuel got:
    case 0n Tuple{words, _}:
      Past{Cur{words, 0n, at}, shallow(state)}
    case 1n+more Tuple{words, octet}:
      flat.go(more, Octets.peek(words, U32.add(at, 1)), U32.add(at, 1), nest(state, octet))

# the place the scan was asked at, with its answer
def flat.back(scanned: Past, left: Nat, at: U32) -> Past:
  match scanned:
    case Past{Cur{words, _, _}, ok}:
      Past{Cur{words, left, at}, ok}

def again.on(strayed: Bool, end: Nat, words: Array<U32>, +left: Nat, +at: U32) -> Past:
  match strayed:
    case True{}:
      flat.back(flat.go(Nat.sub(left, end), Octets.peek(words, at), at, Flat{}), left, at)
    case False{}:
      Past{Cur{words, left, at}, False{}}

# Whether a record whose reading failed, with `end` octets left, is read again
# from its `{`, which left the cursor at `st`: when it failed at a member's name,
# and no object read until then holds another. Without the second, a record in a
# record in a record would be read twice at every depth, which doubles each
# time; with it, no octet is walked more than a few times at any depth.
def again(mark: U32, end: Nat, st: Cur) -> Past:
  match st:
    case Cur{words, left, at}:
      again.on(U32.is_eq(mark, 4294967295), end, words, left, at)

# --- a value of a shape ---

# what is to be read next, with what the reading needs
type Mode is Type:
  # the whole text's value: a record there skips no member
  Top{shape: S.Shape, st: Cur}
  # a value of a shape
  Val{shape: S.Shape, st: Cur}
  # an array, after what `arr` saw
  Open{+of: S.Shape, arr: Arr}
  # the items after one that was read
  After{+of: S.Shape, out: Out<S.Of(of)>, acc: List<&2, S.Of(of)>}
  # the items after a comma that was, or wasn't, passed
  Comma{+of: S.Shape, past: Past, acc: List<&2, S.Of(of)>}
  # a value that may be null
  Null{+of: S.Shape, perhaps: Perhaps}
  # an optional field's value, by whether it is null
  Opted{+of: S.Shape, perhaps: Perhaps}
  # a record, after its `{`
  Record{shape: S.Shape, past: Past, skips: Bool}
  # a record's fields from here; `record` is its whole shape, `first` when no member
  # was passed
  Fields{shape: S.Shape, record: S.Shape, skips: Bool, first: Bool, st: Cur}
  # a field, by whether the next member is its
  Field{+name: String, +says: String, +presence: S.Presence, +of: S.Shape, +rest: S.Shape,
    record: S.Shape, skips: Bool, first: Bool, try: Try}
  # a field whose name the next member doesn't have, by whether that member was
  # skipped
  Miss{+name: String, +says: String, +presence: S.Presence, +of: S.Shape, +rest: S.Shape,
    record: S.Shape, skips: Bool, first: Bool, skipped: Skipped}
  # the fields after one whose value is known
  Then{+presence: S.Presence, +of: S.Shape, +rest: S.Shape, record: S.Shape, skips: Bool, first: Bool,
    out: Out<S.Held(presence, S.Of(of))>}
  # a record's end, by whether its `}` was passed
  Shut{record: S.Shape, skips: Bool, first: Bool, past: Past}
  # a record's end, by whether a member before it was skipped
  Shutting{record: S.Shape, skips: Bool, skipped: Skipped}
  # after the fields were read in their order
  Again{+shape: S.Shape, skips: Bool, left: Nat, at: U32, out: Out<S.Of(shape)>}
  # by whether it may be read again
  Anew{+shape: S.Shape, skips: Bool, past: Past}
  # the members left in any order, by whether the object's `}` was passed
  Pick{+shape: S.Shape, skips: Bool, first: Bool, slots: Slots(shape), past: Past}
  # after a member was given to the fields, from where it started
  Picked{+shape: S.Shape, skips: Bool, first: Bool, slots: Slots(shape), left: Nat, at: U32,
    out: Out<Slots(shape)>}
  # after a member that no field took was skipped, or wasn't
  Passed{+shape: S.Shape, skips: Bool, slots: Slots(shape), skipped: Skipped}
  # a member, after its quote, among these fields
  Put{+shape: S.Shape, slots: Slots(shape), past: Past}
  # a member, by whether it has this field's name
  Hit{+presence: S.Presence, +of: S.Shape, +rest: S.Shape, slots: Slots(rest), try: Try}

# what a mode reads
def Reads(m: Mode) -> Data:
  match m:
    case Top{shape, _}:
      S.Of(shape)
    case Val{shape, _}:
      S.Of(shape)
    case Open{of, _}:
      List<&2, S.Of(of)>
    case After{of, _, _}:
      List<&2, S.Of(of)>
    case Comma{of, _, _}:
      List<&2, S.Of(of)>
    case Null{of, _}:
      Maybe<&2, S.Of(of)>
    case Opted{of, _}:
      Maybe<&2, S.Of(of)>
    case Record{shape, _, _}:
      S.Of(shape)
    case Fields{shape, _, _, _, _}:
      S.Of(shape)
    case Field{_, _, presence, of, rest, _, _, _, _}:
      Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>
    case Miss{_, _, presence, of, rest, _, _, _, _}:
      Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>
    case Then{presence, of, rest, _, _, _, _}:
      Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>
    case Shut{_, _, _, _}:
      Unit
    case Shutting{_, _, _}:
      Unit
    case Again{shape, _, _, _, _}:
      S.Of(shape)
    case Anew{shape, _, _}:
      S.Of(shape)
    case Pick{shape, _, _, _, _}:
      S.Of(shape)
    case Picked{shape, _, _, _, _, _, _}:
      S.Of(shape)
    case Passed{shape, _, _, _}:
      S.Of(shape)
    case Put{shape, _, _}:
      Slots(shape)
    case Hit{presence, of, rest, _, _}:
      Sigma<&2, &2, Maybe<&2, S.Held(presence, S.Of(of))>, _ => Slots(rest)>

# nothing, where the walk has nothing to go on with
def lost(m: Mode) -> Out<Reads(m)>:
  match m:
    case Top{_, st}:
      Out{st, None{}}
    case Val{_, st}:
      Out{st, None{}}
    case Open{_, Arr{st, _, _}}:
      Out{st, None{}}
    case After{_, Out{st, _}, _}:
      Out{st, None{}}
    case Comma{_, Past{st, _}, _}:
      Out{st, None{}}
    case Null{_, Perhaps{st, _}}:
      Out{st, None{}}
    case Opted{_, Perhaps{st, _}}:
      Out{st, None{}}
    case Record{_, Past{st, _}, _}:
      Out{st, None{}}
    case Fields{_, _, _, _, st}:
      Out{st, None{}}
    case Field{_, _, _, _, _, _, _, _, Try{st, _}}:
      Out{st, None{}}
    case Miss{_, _, _, _, _, _, _, _, Skipped{st, _}}:
      Out{st, None{}}
    case Then{_, _, _, _, _, _, Out{st, _}}:
      Out{st, None{}}
    case Shut{_, _, _, Past{st, _}}:
      Out{st, None{}}
    case Shutting{_, _, Skipped{st, _}}:
      Out{st, None{}}
    case Again{_, _, _, _, Out{st, _}}:
      Out{st, None{}}
    case Anew{_, _, Past{st, _}}:
      Out{st, None{}}
    case Pick{_, _, _, _, Past{st, _}}:
      Out{st, None{}}
    case Picked{_, _, _, _, _, _, Out{st, _}}:
      Out{st, None{}}
    case Passed{_, _, _, Skipped{st, _}}:
      Out{st, None{}}
    case Put{_, _, Past{st, _}}:
      Out{st, None{}}
    case Hit{_, _, _, _, Try{st, _}}:
      Out{st, None{}}

# one function for every recursion: a shape's parts, an array's items and a
# record's fields. Each call spends one of `fuel`; with none left, or where
# the text goes on otherwise, None
def walk(fuel: Nat, m: Mode) -> Out<Reads(m)>:
  match fuel m:
    case 1n+f Top{S.Row{name, says, presence, of, rest}, st}:
      walk(f, Record{S.Row{name, says, presence, of, rest}, token(st, 3), False{}})
    case 1n+f Top{S.End{}, st}:
      walk(f, Record{S.End{}, token(st, 3), False{}})
    case 1n+f Top{shape, st}:
      walk(f, Val{shape, st})
    case 1n+f Val{S.Str{}, st}:
      text(st)
    case 1n+f Val{S.One{names}, st}:
      among(names, text(st))
    case 1n+f Val{S.Formed{form}, st}:
      formed.text(0n, form, st)
    case 1n+f Val{S.Whole{low, high}, st}:
      whole(low, high, digits(next(st)))
    case 1n+f Val{S.Signed{low, high}, st}:
      signed(low, high, next(st))
    case 1n+f Val{S.Dec{}, st}:
      decimal(next(st))
    case 1n+f Val{S.Flag{}, st}:
      flag(next(st))
    case 1n+f Val{S.Many{+of}, st}:
      walk(f, Open{of, arr(token(st, 1))})
    case 1n+f Val{S.Opt{+of}, st}:
      walk(f, Null{of, perhaps(next(st))})
    case 1n+f Val{S.Named{_, of}, st}:
      walk(f, Val{of, st})
    case 1n+f Val{S.Strict{of}, st}:
      walk(f, Record{of, token(st, 3), False{}})
    case 1n+f Val{S.End{}, st}:
      walk(f, Record{S.End{}, token(st, 3), True{}})
    case 1n+f Val{S.Row{name, says, presence, of, rest}, st}:
      walk(f, Record{S.Row{name, says, presence, of, rest}, token(st, 3), True{}})
    case 1n+(+f) Open{+of, Arr{st, True{}, False{}}}:
      walk(f, After{of, walk(f, Val{of, st}), []})
    case 1n+f Open{of, Arr{st, True{}, True{}}}:
      Out{st, Some{[]}}
    case 1n+f After{+of, Out{st, Some{value}}, acc}:
      walk(f, Comma{of, token(st, 6), value <> acc})
    case 1n+(+f) Comma{+of, Past{st, True{}}, acc}:
      walk(f, After{of, walk(f, Val{of, st}), acc})
    case 1n+f Comma{of, Past{st, False{}}, acc}:
      items.end(S.Of(of), token(st, 2), acc)
    case 1n+f Null{of, Perhaps{st, True{}}}:
      null(S.Of(of), lit("null", st))
    case 1n+f Null{of, Perhaps{st, False{}}}:
      just(S.Of(of), walk(f, Val{of, st}))
    case 1n+f Opted{of, Perhaps{st, True{}}}:
      cleared.null(of, lit("null", st))
    case 1n+f Opted{of, Perhaps{st, False{}}}:
      just(S.Of(of), walk(f, Val{of, st}))
    case 1n+f Record{+shape, Past{Cur{words, +left, +at}, True{}}, +skips}:
      walk(f, Again{shape, skips, left, at, walk(f, Fields{shape, shape, skips, True{}, Cur{words, left, at}})})
    case 1n+f Again{shape, _, _, _, Out{st, Some{value}}}:
      Out{st, Some{value}}
    case 1n+f Again{shape, skips, left, at, Out{Cur{words, end, mark}, None{}}}:
      walk(f, Anew{shape, skips, again(mark, end, Cur{words, left, at})})
    case 1n+f Anew{+shape, skips, Past{st, True{}}}:
      walk(f, Pick{shape, skips, True{}, unread(shape), token(st, 4)})
    case 1n+f Fields{S.End{}, record, skips, first, st}:
      walk(f, Shut{record, skips, first, token(st, 4)})
    case 1n+f Fields{S.Row{+name, says, +presence, +of, +rest}, record, skips, +first, st}:
      walk(f, Field{name, says, presence, of, rest, record, skips, first, try.member(first, name, st)})
    case 1n+f Shut{_, _, _, Past{st, True{}}}:
      Out{st, Some{Unit{}}}
    case 1n+f Shut{+record, +skips, first, Past{st, False{}}}:
      walk(f, Shutting{record, skips, skip.member(skips, record, first, st)})
    case 1n+f Shutting{record, skips, Skipped{st, True{}}}:
      walk(f, Fields{S.End{}, record, skips, False{}, st})
    case 1n+(+f) Field{_, _, S.Needed{}, +of, +rest, record, skips, _, Try{st, True{}}}:
      walk(f, Then{S.Needed{}, of, rest, record, skips, False{}, walk(f, Val{of, st})})
    case 1n+(+f) Field{_, _, S.Optional{}, +of, +rest, record, skips, _, Try{st, True{}}}:
      walk(f, Then{S.Optional{}, of, rest, record, skips, False{}, walk(f, Opted{of, perhaps(next(st))})})
    case 1n+(+f) Field{_, _, S.Or{value}, +of, +rest, record, skips, _, Try{st, True{}}}:
      walk(f, Then{S.Or{value}, of, rest, record, skips, False{}, walk(f, Val{of, st})})
    case 1n+(+f) Field{_, _, S.Omittable{}, +of, +rest, record, skips, _, Try{st, True{}}}:
      walk(f, Then{S.Omittable{}, of, rest, record, skips, False{}, just(S.Of(of), walk(f, Val{of, st}))})
    case 1n+f Field{name, says, presence, of, rest, +record, +skips, +first, Try{st, False{}}}:
      walk(f, Miss{name, says, presence, of, rest, record, skips, first, skip.member(skips, record, first, st)})
    case 1n+f Miss{name, says, presence, of, rest, record, skips, _, Skipped{st, True{}}}:
      walk(f, Fields{S.Row{name, says, presence, of, rest}, record, skips, False{}, st})
    case 1n+f Miss{_, _, S.Optional{}, +of, +rest, record, skips, first, Skipped{st, False{}}}:
      walk(f, Then{S.Optional{}, of, rest, record, skips, first, Out{st, Some{None{}}}})
    case 1n+f Miss{_, _, S.Or{+value}, +of, +rest, record, skips, first, Skipped{st, False{}}}:
      walk(f, Then{S.Or{value}, of, rest, record, skips, first,
        Out{st, Quick.first(S.Of(of), Quick.read.turns(of, [value], of))}})
    case 1n+f Miss{_, _, S.Omittable{}, +of, +rest, record, skips, first, Skipped{st, False{}}}:
      walk(f, Then{S.Omittable{}, of, rest, record, skips, first, Out{st, Some{None{}}}})
    case 1n+f Then{+presence, +of, +rest, record, skips, first, Out{st, Some{value}}}:
      pair(S.Held(presence, S.Of(of)), S.Of(rest), value, walk(f, Fields{rest, record, skips, first, st}))
    case 1n+f Pick{shape, _, _, slots, Past{st, True{}}}:
      Out{st, finish(shape, slots)}
    case 1n+(+f) Pick{+shape, skips, +first, +slots, Past{Cur{words, +left, +at}, False{}}}:
      walk(f, Picked{shape, skips, first, slots, left, at,
        walk(f, Put{shape, slots, member.open(first, Cur{words, left, at})})})
    case 1n+f Picked{shape, skips, _, _, _, _, Out{st, Some{slots}}}:
      walk(f, Pick{shape, skips, False{}, slots, token(st, 4)})
    case 1n+f Picked{+shape, +skips, first, slots, left, at, Out{Cur{words, _, _}, None{}}}:
      walk(f, Passed{shape, skips, slots, skip.member(skips, shape, first, Cur{words, left, at})})
    case 1n+f Passed{shape, skips, slots, Skipped{st, True{}}}:
      walk(f, Pick{shape, skips, False{}, slots, token(st, 4)})
    case 1n+f Put{S.Row{name, _, presence, of, rest}, Tuple{None{}, others}, Past{st, True{}}}:
      walk(f, Hit{presence, of, rest, others, slot.try(Past{st, True{}}, name)})
    case 1n+f Put{S.Row{_, _, presence, of, rest}, Tuple{Some{value}, others}, past}:
      stored.kept(S.Held(presence, S.Of(of)), Slots(rest), value, walk(f, Put{rest, others, past}))
    case 1n+(+f) Hit{S.Needed{}, +of, rest, others, Try{st, True{}}}:
      stored(S.Of(of), Slots(rest), walk(f, Val{of, st}), others)
    case 1n+(+f) Hit{S.Optional{}, +of, rest, others, Try{st, True{}}}:
      stored(Maybe<&2, S.Of(of)>, Slots(rest), walk(f, Opted{of, perhaps(next(st))}), others)
    case 1n+(+f) Hit{S.Or{_}, +of, rest, others, Try{st, True{}}}:
      stored(S.Of(of), Slots(rest), walk(f, Val{of, st}), others)
    case 1n+(+f) Hit{S.Omittable{}, +of, rest, others, Try{st, True{}}}:
      stored(Maybe<&2, S.Of(of)>, Slots(rest), just(S.Of(of), walk(f, Val{of, st})), others)
    case 1n+f Hit{presence, of, rest, others, Try{st, False{}}}:
      pair(Maybe<&2, S.Held(presence, S.Of(of))>, Slots(rest), None{}, walk(f, Put{rest, others, Past{st, True{}}}))
    case 1n+f Miss{_, _, S.Needed{}, +of, +rest, _, _, _, Skipped{st, False{}}}:
      strayed(Sigma<&2, &2, S.Of(of), _ => S.Of(rest)>, st)
    case 1n+f Shutting{_, _, Skipped{st, False{}}}:
      strayed(Unit, st)
    case _ m:
      lost(m)

# --- the whole text ---

# the words back, and the value when the walk took the whole text
type Took<-A: Data> is Type:
  Took{words: Array<U32>, got: Maybe<&2, A>}

# a value, when nothing but blanks is left after it
def done.at(-A: Data, seen: Seen, value: A) -> Took<A>:
  match seen:
    case Seen{words, 0n, _, _}:
      Took{words, Some{value}}
    case Seen{words, _, _, _}:
      Took{words, None{}}

# what a walk of a whole text took
def done(-A: Data, out: Out<A>) -> Took<A>:
  match out:
    case Out{Cur{words, _, _}, None{}}:
      Took{words, None{}}
    case Out{st, Some{value}}:
      done.at(A, next(st), value)

# `proper` shapes only: a record with a name twice is read otherwise
def read.on(proper: Bool, +shape: S.Shape, +len: U32, words: Array<U32>) -> Took<S.Of(shape)>:
  match proper:
    case True{}:
      done(S.Of(shape), walk(Nat.add(64n, U32.to_nat(len)), Top{shape, Cur{words, U32.to_nat(len), 0}}))
    case False{}:
      Took{words, None{}}

# the value of a shape that a text's `len` octets write the common way
def read(+shape: S.Shape, +len: U32, words: Array<U32>) -> Took<S.Of(shape)>:
  read.on(Declared.proper(shape), shape, len, words)
