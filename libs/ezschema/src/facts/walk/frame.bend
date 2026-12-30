# A reader that was given one value alone goes on as the reader that has it
# inside arrays and objects: what is open around the value stays below.
import Base
import ezjson@1.14.0.0/src/lex.bend as Lex
import ezjson@1.14.0.0/src/parse.bend as Parse
import ezjson@1.14.0.0/src/octets.bend as Octets
import ezjson@1.14.0.0/src/read.bend as Read
import ezjson@1.14.0.0/src/utf8.bend as Utf8
import ezjson@1.14.0.0/src/value.bend as V
import ../../facts/bools.bend as Bools
import ./strings.bend as Str

# --- where the value stands, and where the reader is in it ---

# where a value may be read: at the root, as an item, or as a member's value
type Place is Data:  # noqa: L001 only proofs read it
  Rooted{}
  Item{items: V.Json}
  Member{pairs: V.Json, key: String}

# what the reader has open there
def top.of(pl: Place) -> Read.Top:
  match pl:
    case Rooted{}:
      Read.Start{}
    case Item{items}:
      Read.Open{Parse.FArr{items, Parse.SValue{}}}
    case Member{pairs, key}:
      Read.Open{Parse.FObj{pairs, key, Parse.SValue{}}}

# the frames below the value's own
def under(pl: Place, more: List<&2, Parse.Frame>) -> List<&2, Parse.Frame>:  # noqa: L001 only proofs read it
  match pl:
    case Rooted{}:
      Nil{}
    case Item{items}:
      Parse.FArr{items, Parse.SValue{}} <> more
    case Member{pairs, key}:
      Parse.FObj{pairs, key, Parse.SValue{}} <> more

# what the lone reader has open: nothing, or some of the value
type Ft is Data:  # noqa: L001 only proofs read it
  Top{}
  Sub{frame: Parse.Frame, more: List<&2, Parse.Frame>}

# what it is inside of
type Md is Data:  # noqa: L001 only proofs read it
  MIdle{}
  MWord{}
  MIn{inner: Str.Inner}

# the lone reader: going on, with the whole value, or refused
type F is Data:  # noqa: L001 only proofs read it
  Going{m: Md, buf: List<&2, Char>, ft: Ft}
  Full{val: V.Json}
  Spoil{}

# the reader's mode
def mode.of(m: Md) -> Lex.Mode:
  match m:
    case MIdle{}:
      Lex.Idle{}
    case MWord{}:
      Lex.Word{}
    case MIn{inner}:
      Str.mode.of(inner)

# its root and frame
def ft.top(+ft: Ft) -> Read.Top:
  match ft:
    case Top{}:
      Read.Start{}
    case Sub{frame, _}:
      Read.Open{frame}

# its other frames
def ft.more(+ft: Ft) -> List<&2, Parse.Frame>:
  match ft:
    case Top{}:
      Nil{}
    case Sub{_, more}:
      more

# the lone reader itself
def alone(f: F) -> Read.Read:  # noqa: L001 only proofs read it
  match f:
    case Going{m, buf, +ft}:
      Read.Read{mode.of(m), buf, ft.top(ft), ft.more(ft)}
    case Full{val}:
      Read.idle(Read.Root{val}, [])
    case Spoil{}:
      Read.bad()

# the reader that has the value at a place
def placed(+pl: Place, +more: List<&2, Parse.Frame>, f: F) -> Read.Read:  # noqa: L001 only proofs read it
  match f:
    case Going{m, buf, Top{}}:
      Read.Read{mode.of(m), buf, top.of(pl), more}
    case Going{m, buf, Sub{frame, below}}:
      Read.Read{mode.of(m), buf, Read.Open{frame}, List.append(&2, Parse.Frame, below, under(pl, more))}
    case Full{val}:
      Read.put(val, top.of(pl), more)
    case Spoil{}:
      Read.bad()

# the placed reader follows, when the lone one has not refused
def Follows(+pl: Place, +more: List<&2, Parse.Frame>, two: Read.Read, f: F) -> Type:  # noqa: L001 only proofs read it
  match f:
    case Spoil{}:
      Unit
    case _:
      {two == placed(pl, more, f) : Read.Read}

# a step of both
def Stepd(+pl: Place, +more: List<&2, Parse.Frame>, +one: Read.Read, +two: Read.Read) -> Type:  # noqa: L001
  &f: F -> {one == alone(f) : Read.Read} & Follows(pl, more, two, f)

# a refused step says nothing of the placed reader
def spoiled(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +one: Read.Read,
  -two: Read.Read,
  e: {one == Read.bad() : Read.Read}
) -> Stepd(pl, more, one, two):
  (Spoil{}, (e, Unit{}))

# the placed reader's top and frames
def top(pl: Place, +ft: Ft) -> Read.Top:  # noqa: L001 only proofs read it
  match ft:
    case Top{}:
      top.of(pl)
    case Sub{frame, _}:
      Read.Open{frame}

# and its frames
def rest(+pl: Place, +more: List<&2, Parse.Frame>, +ft: Ft) -> List<&2, Parse.Frame>:  # noqa: L001 only proofs read it
  match ft:
    case Top{}:
      more
    case Sub{_, below}:
      List.append(&2, Parse.Frame, below, under(pl, more))

# --- a value lands ---

# into one of the value's own frames
def put.sub(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +val: V.Json,
  frame: Parse.Frame,
  +below: List<&2, Parse.Frame>
) -> Stepd(pl, more, Read.put(val, Read.Open{frame}, below),
    Read.put(val, Read.Open{frame}, List.append(&2, Parse.Frame, below, under(pl, more)))):
  match frame:
    case Parse.FArr{+items, Parse.SValue{}}:
      (Going{MIdle{}, [], Sub{Parse.FArr{V.JCons{val, items}, Parse.SComma{}}, below}}, ({==}, {==}))
    case Parse.FArr{_, Parse.SComma{}}:
      (Spoil{}, ({==}, Unit{}))
    case Parse.FArr{_, Parse.SKey{}}:
      (Spoil{}, ({==}, Unit{}))
    case Parse.FArr{_, Parse.SColon{}}:
      (Spoil{}, ({==}, Unit{}))
    case Parse.FObj{+pairs, +key, Parse.SValue{}}:
      (Going{MIdle{}, [], Sub{Parse.FObj{V.JPair{key, val, pairs}, "", Parse.SComma{}}, below}}, ({==}, {==}))
    case Parse.FObj{_, _, Parse.SComma{}}:
      (Spoil{}, ({==}, Unit{}))
    case Parse.FObj{_, _, Parse.SKey{}}:
      (Spoil{}, ({==}, Unit{}))
    case Parse.FObj{_, _, Parse.SColon{}}:
      (Spoil{}, ({==}, Unit{}))

# a value into what is open
def put(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +val: V.Json,
  +ft: Ft
) -> Stepd(pl, more, Read.put(val, ft.top(ft), ft.more(ft)),
  Read.put(val, top(pl, ft), rest(pl, more, ft))):
  match ft:
    case Top{}:
      (Full{val}, ({==}, {==}))
    case Sub{frame, +below}:
      put.sub(pl, more, val, frame, below)

# the outermost end puts the value at its place
def closed.root(
  pl: Place,
  +more: List<&2, Parse.Frame>,
  +val: V.Json
) -> {Read.put.closed(val, under(pl, more)) == Read.put(val, top.of(pl), more) : Read.Read}:
  match pl:
    case Rooted{}:
      {==}
    case Item{_}:
      {==}
    case Member{_, _}:
      {==}

# a value's end closes the innermost
def closed(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +val: V.Json,
  below: List<&2, Parse.Frame>
) -> Stepd(pl, more, Read.put.closed(val, below),
    Read.put.closed(val, List.append(&2, Parse.Frame, below, under(pl, more)))):
  match below:
    case Nil{}:
      (Full{val}, ({==}, closed.root(pl, more, val)))
    case Con{frame, +rest}:
      put.sub(pl, more, val, frame, rest)

# --- between tokens ---

# the outermost opens at its place
def open.root(
  pl: Place,
  +more: List<&2, Parse.Frame>,
  +frame: Parse.Frame
) -> {Read.open(frame, top.of(pl), more) == Read.idle(Read.Open{frame}, under(pl, more)) : Read.Read}:
  match pl:
    case Rooted{}:
      {==}
    case Item{_}:
      {==}
    case Member{_, _}:
      {==}

# a `[` or a `{`
def open(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +frame: Parse.Frame,
  +ft: Ft
) -> Stepd(pl, more, Read.open(frame, ft.top(ft), ft.more(ft)),
  Read.open(frame, top(pl, ft), rest(pl, more, ft))):
  match ft:
    case Top{}:
      (Going{MIdle{}, [], Sub{frame, []}}, ({==}, open.root(pl, more, frame)))
    case Sub{Parse.FArr{+items, Parse.SValue{}}, +below}:
      (Going{MIdle{}, [], Sub{frame, Parse.FArr{items, Parse.SValue{}} <> below}}, ({==}, {==}))
    case Sub{Parse.FObj{+pairs, +key, Parse.SValue{}}, +below}:
      (Going{MIdle{}, [], Sub{frame, Parse.FObj{pairs, key, Parse.SValue{}} <> below}}, ({==}, {==}))
    case Sub{Parse.FArr{_, Parse.SComma{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SColon{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SComma{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SColon{}}, _}:
      (Spoil{}, ({==}, Unit{}))

# a `]`
def close.arr(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +ft: Ft
) -> Stepd(pl, more, Read.close.arr(ft.top(ft), ft.more(ft)),
  Read.close.arr(top(pl, ft), rest(pl, more, ft))):
  match ft:
    case Top{}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{V.JNil{}, Parse.SValue{}}, +below}:
      closed(pl, more, V.JArr{V.JNil{}}, below)
    case Sub{Parse.FArr{+items, Parse.SComma{}}, +below}:
      closed(pl, more, V.JArr{V.reverse(items, V.JNil{})}, below)
    case Sub{Parse.FArr{V.JNull{}, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{V.JBool{_}, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{V.JNum{_}, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{V.JStr{_}, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{V.JArr{_}, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{V.JObj{_}, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{V.JCons{_, _}, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{V.JPair{_, _, _}, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{V.JSpan{_, _}, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{V.JBind{_, _, _, _}, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SColon{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SComma{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SColon{}}, _}:
      (Spoil{}, ({==}, Unit{}))

# a `}`
def close.obj(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +ft: Ft
) -> Stepd(pl, more, Read.close.obj(ft.top(ft), ft.more(ft)),
  Read.close.obj(top(pl, ft), rest(pl, more, ft))):
  match ft:
    case Top{}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{V.JNil{}, _, Parse.SKey{}}, +below}:
      closed(pl, more, V.JObj{V.JNil{}}, below)
    case Sub{Parse.FObj{+pairs, _, Parse.SComma{}}, +below}:
      closed(pl, more, V.JObj{V.reverse(pairs, V.JNil{})}, below)
    case Sub{Parse.FObj{V.JNull{}, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{V.JBool{_}, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{V.JNum{_}, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{V.JStr{_}, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{V.JArr{_}, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{V.JObj{_}, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{V.JCons{_, _}, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{V.JPair{_, _, _}, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{V.JSpan{_, _}, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{V.JBind{_, _, _, _}, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SColon{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SComma{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SColon{}}, _}:
      (Spoil{}, ({==}, Unit{}))

# a `,`
def comma(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +ft: Ft
) -> Stepd(pl, more, Read.comma(ft.top(ft), ft.more(ft)),
  Read.comma(top(pl, ft), rest(pl, more, ft))):
  match ft:
    case Top{}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{+items, Parse.SComma{}}, +below}:
      (Going{MIdle{}, [], Sub{Parse.FArr{items, Parse.SValue{}}, below}}, ({==}, {==}))
    case Sub{Parse.FObj{+pairs, _, Parse.SComma{}}, +below}:
      (Going{MIdle{}, [], Sub{Parse.FObj{pairs, "", Parse.SKey{}}, below}}, ({==}, {==}))
    case Sub{Parse.FArr{_, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SColon{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SColon{}}, _}:
      (Spoil{}, ({==}, Unit{}))

# a `:`
def colon(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +ft: Ft
) -> Stepd(pl, more, Read.colon(ft.top(ft), ft.more(ft)),
  Read.colon(top(pl, ft), rest(pl, more, ft))):
  match ft:
    case Top{}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{+pairs, +key, Parse.SColon{}}, +below}:
      (Going{MIdle{}, [], Sub{Parse.FObj{pairs, key, Parse.SValue{}}, below}}, ({==}, {==}))
    case Sub{Parse.FObj{_, _, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FObj{_, _, Parse.SComma{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SValue{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SComma{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SKey{}}, _}:
      (Spoil{}, ({==}, Unit{}))
    case Sub{Parse.FArr{_, Parse.SColon{}}, _}:
      (Spoil{}, ({==}, Unit{}))

# a bracket, a comma or a colon
def punct(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  tok: Lex.Tok,
  +ft: Ft
) -> Stepd(pl, more, Read.punct(tok, ft.top(ft), ft.more(ft)),
  Read.punct(tok, top(pl, ft), rest(pl, more, ft))):
  match tok:
    case Lex.TOpenArr{}:
      open(pl, more, Parse.FArr{V.JNil{}, Parse.SValue{}}, ft)
    case Lex.TOpenObj{}:
      open(pl, more, Parse.FObj{V.JNil{}, "", Parse.SKey{}}, ft)
    case Lex.TCloseArr{}:
      close.arr(pl, more, ft)
    case Lex.TCloseObj{}:
      close.obj(pl, more, ft)
    case Lex.TColon{}:
      colon(pl, more, ft)
    case Lex.TComma{}:
      comma(pl, more, ft)
    case Lex.TStr{_}:
      (Spoil{}, ({==}, Unit{}))
    case Lex.TWord{_}:
      (Spoil{}, ({==}, Unit{}))
    case Lex.TBad{}:
      (Spoil{}, ({==}, Unit{}))

# the placed reader of a text that opened
def quoted(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +ft: Ft
) -> {Read.Read{Lex.Str{}, [], top(pl, ft), rest(pl, more, ft)}
  == placed(pl, more, Going{MIn{Str.IStr{}}, [], ft})
    : Read.Read}:
  match ft:
    case Top{}:
      {==}
    case Sub{_, _}:
      {==}

# after a blank
def spaced(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +ft: Ft
) -> {Read.idle(top(pl, ft), rest(pl, more, ft)) == placed(pl, more,
  Going{MIdle{}, [], ft}) : Read.Read}:
  match ft:
    case Top{}:
      {==}
    case Sub{_, _}:
      {==}

# inside a word
def worded(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +ch: Char,
  +ft: Ft
) -> {Read.Read{Lex.Word{}, [ch], top(pl, ft), rest(pl, more, ft)}
  == placed(pl, more, Going{MWord{}, [ch], ft})
    : Read.Read}:
  match ft:
    case Top{}:
      {==}
    case Sub{_, _}:
      {==}

# a character between tokens
def between(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  cls: Lex.Class,
  +ch: Char,
  +ft: Ft
) -> Stepd(pl, more, Read.between(cls, ch, ft.top(ft), ft.more(ft)),
    Read.between(cls, ch, top(pl, ft), rest(pl, more, ft))):
  match cls:
    case Lex.CPunct{tok}:
      punct(pl, more, tok, ft)
    case Lex.CQuote{}:
      (Going{MIn{Str.IStr{}}, [], ft}, ({==}, quoted(pl, more, ft)))
    case Lex.CSpace{}:
      (Going{MIdle{}, [], ft}, ({==}, spaced(pl, more, ft)))
    case Lex.CBack{}:
      (Spoil{}, ({==}, Unit{}))
    case Lex.COther{}:
      (Going{MWord{}, [ch], ft}, ({==}, worded(pl, more, ch, ft)))

# --- a string's end ---

# at the value's own place a string is a value
def name.root(
  pl: Place,
  +more: List<&2, Parse.Frame>,
  +txt: String
) -> {Read.put.str(txt, top.of(pl), more) == Read.put(V.JStr{txt}, top.of(pl), more) : Read.Read}:
  match pl:
    case Rooted{}:
      {==}
    case Item{_}:
      {==}
    case Member{_, _}:
      {==}

# a string where a name has to be, or a value
def put.str(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +txt: String,
  +ft: Ft
) -> Stepd(pl, more, Read.put.str(txt, ft.top(ft), ft.more(ft)),
  Read.put.str(txt, top(pl, ft), rest(pl, more, ft))):
  match ft:
    case Top{}:
      (Full{V.JStr{txt}}, ({==}, name.root(pl, more, txt)))
    case Sub{Parse.FObj{+pairs, _, Parse.SKey{}}, +below}:
      (Going{MIdle{}, [], Sub{Parse.FObj{pairs, txt, Parse.SColon{}}, below}}, ({==}, {==}))
    case Sub{Parse.FArr{+x, Parse.SValue{}}, +below}:
      put.sub(pl, more, V.JStr{txt}, Parse.FArr{x, Parse.SValue{}}, below)
    case Sub{Parse.FArr{+x, Parse.SComma{}}, +below}:
      put.sub(pl, more, V.JStr{txt}, Parse.FArr{x, Parse.SComma{}}, below)
    case Sub{Parse.FArr{+x, Parse.SKey{}}, +below}:
      put.sub(pl, more, V.JStr{txt}, Parse.FArr{x, Parse.SKey{}}, below)
    case Sub{Parse.FArr{+x, Parse.SColon{}}, +below}:
      put.sub(pl, more, V.JStr{txt}, Parse.FArr{x, Parse.SColon{}}, below)
    case Sub{Parse.FObj{+x, +k, Parse.SValue{}}, +below}:
      put.sub(pl, more, V.JStr{txt}, Parse.FObj{x, k, Parse.SValue{}}, below)
    case Sub{Parse.FObj{+x, +k, Parse.SComma{}}, +below}:
      put.sub(pl, more, V.JStr{txt}, Parse.FObj{x, k, Parse.SComma{}}, below)
    case Sub{Parse.FObj{+x, +k, Parse.SColon{}}, +below}:
      put.sub(pl, more, V.JStr{txt}, Parse.FObj{x, k, Parse.SColon{}}, below)

# --- inside a text ---

# the state of a text a reader is in, from the reader alone
def inner.of(mode: Lex.Mode) -> Str.Inner:
  match mode:
    case Lex.Esc{}:
      Str.IEsc{}
    case Lex.Uni{left, acc}:
      Str.IUni{left, acc}
    case Lex.Hi{hi}:
      Str.IHi{hi}
    case Lex.HiEsc{hi}:
      Str.IHiEsc{hi}
    case Lex.Lo{left, acc, hi}:
      Str.ILo{left, acc, hi}
    case _:
      Str.IStr{}

# what a lone reader tells of its text
def unfresh(rd: Read.Read) -> Str.St:  # noqa: L001 only proofs read it
  match rd:
    case Read.Read{Lex.Bad{}, _, _, _}:
      Str.Spoilt{}
    case Read.Read{Lex.Idle{}, _, Read.Root{V.JStr{txt}}, _}:
      Str.Said{txt}
    case Read.Read{mode, buf, _, _}:
      Str.In{inner.of(mode), buf}

# and it tells it right
def unfresh_fresh(s: Str.St) -> {unfresh(Str.fresh(s)) == s : Str.St}:
  match s:
    case Str.In{Str.IStr{}, _}:
      {==}
    case Str.In{Str.IEsc{}, _}:
      {==}
    case Str.In{Str.IUni{_, _}, _}:
      {==}
    case Str.In{Str.IHi{_}, _}:
      {==}
    case Str.In{Str.IHiEsc{_}, _}:
      {==}
    case Str.In{Str.ILo{_, _, _}, _}:
      {==}
    case Str.Spoilt{}:
      {==}
    case Str.Said{_}:
      {==}

# so two states a lone reader stands the same in are one
def same_text(+one: Str.St, +two: Str.St, e: {Str.fresh(one) == Str.fresh(two) : Read.Read}) ->  # noqa: S003
  {one == two : Str.St}:
  Equal.trans(Str.St, one, unfresh(Str.fresh(one)), two,
    Equal.sym(Str.St, unfresh(Str.fresh(one)), one, unfresh_fresh(one)),
    Equal.trans(Str.St, unfresh(Str.fresh(one)), unfresh(Str.fresh(two)), two,
      Equal.cong(Read.Read, Str.St, rd => unfresh(rd), Str.fresh(one), Str.fresh(two), e), unfresh_fresh(two)))

# the placed reader inside a text
def held(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +ft: Ft,
  +m: Str.Inner,
  +buf: List<&2, Char>
) -> {Str.real(top(pl, ft), rest(pl, more, ft), Str.In{m, buf})
  == placed(pl, more, Going{MIn{m}, buf, ft})
    : Read.Read}:
  match ft:
    case Top{}:
      {==}
    case Sub{_, _}:
      {==}

# the reader whose text is over, or goes on, at both places
def said(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +ft: Ft,
  s: Str.St,
  -one: Read.Read,
  -two: Read.Read,
  e1: {one == Str.real(ft.top(ft), ft.more(ft), s) : Read.Read},
  e2: {two == Str.real(top(pl, ft), rest(pl, more, ft), s) : Read.Read}
) -> Stepd(pl, more, one, two):
  match s:
    case Str.In{+m, +buf}:
      (Going{MIn{m}, buf, ft}, (e1,
        Equal.trans(Read.Read, two, Str.real(top(pl, ft), rest(pl, more, ft), Str.In{m, buf}),
          placed(pl, more, Going{MIn{m}, buf, ft}), e2, held(pl, more, ft, m, buf))))
    case Str.Spoilt{}:
      (Spoil{}, (e1, Unit{}))
    case Str.Said{+txt}:
      %Equal.sym(Read.Read, one, Read.put.str(txt, ft.top(ft), ft.more(ft)), e1) : Stepd(pl, more, _, two)
      %Equal.sym(Read.Read, two, Read.put.str(txt, top(pl, ft), rest(pl, more, ft)), e2) :
        Stepd(pl, more, Read.put.str(txt, ft.top(ft), ft.more(ft)), _)
      put.str(pl, more, txt, ft)

# one character to a text, at both places, from the two readers' accounts: `lone`
# is what the text's reader alone comes to
def in.both(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +ft: Ft,
  -lone: Read.Read,
  -one: Read.Read,
  -two: Read.Read,
  here: Str.Rel(ft.top(ft), ft.more(ft), lone, one),
  there: Str.Rel(top(pl, ft), rest(pl, more, ft), lone, two)
) -> Stepd(pl, more, one, two):
  (+s, p1) = here
  (e_lone, e_one) = p1
  (+t, p2) = there
  (e_again, e_two) = p2
  +same = {same_text(t, s, Equal.trans(Read.Read, Str.fresh(t), lone, Str.fresh(s),
    Equal.sym(Read.Read, lone, Str.fresh(t), e_again), e_lone)) : {t == s : Str.St}}
  said(pl, more, ft, s, one, two, e_one,
    %same : {two == Str.real(top(pl, ft), rest(pl, more, ft), _) : Read.Read}
    e_two)

# one character inside a text
def in.step(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +m: Str.Inner,
  +buf: List<&2, Char>,
  +ft: Ft,
  +ch: Char
) -> Stepd(pl, more, Read.feed(ch, Str.real(ft.top(ft), ft.more(ft), Str.In{m, buf})),
    Read.feed(ch, Str.real(top(pl, ft), rest(pl, more, ft), Str.In{m, buf}))):
  in.both(pl, more, ft, Read.feed(ch, Str.fresh(Str.In{m, buf})),
    Read.feed(ch, Str.real(ft.top(ft), ft.more(ft), Str.In{m, buf})),
    Read.feed(ch, Str.real(top(pl, ft), rest(pl, more, ft), Str.In{m, buf})),
    Str.one(ft.top(ft), ft.more(ft), Str.In{m, buf}, ch, {==}),
    Str.one(top(pl, ft), rest(pl, more, ft), Str.In{m, buf}, ch, {==}))

# --- any character ---

# a word outside every bracket takes only more of itself: what ends it ends the
# value
def Safe(f: F, cp: U32) -> Data:  # noqa: L001 only proofs read it
  match f:
    case Going{MWord{}, _, Top{}}:
      {Read.kind(cp) == Lex.COther{} : Lex.Class}
    case Full{_}:
      Empty
    case _:
      Unit

# a character after a word that was put into a frame
def after.sub(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +cls: Lex.Class,
  +ch: Char,
  +val: V.Json,
  frame: Parse.Frame,
  +below: List<&2, Parse.Frame>
) -> Stepd(pl, more, Read.after(cls, ch, Read.put(val, Read.Open{frame}, below)),
    Read.after(cls, ch, Read.put(val, Read.Open{frame},
      List.append(&2, Parse.Frame, below, under(pl, more))))):
  match frame:
    case Parse.FArr{+items, Parse.SValue{}}:
      between(pl, more, cls, ch, Sub{Parse.FArr{V.JCons{val, items}, Parse.SComma{}}, below})
    case Parse.FObj{+pairs, +key, Parse.SValue{}}:
      between(pl, more, cls, ch, Sub{Parse.FObj{V.JPair{key, val, pairs}, "", Parse.SComma{}}, below})
    case Parse.FArr{_, Parse.SComma{}}:
      (Spoil{}, ({==}, Unit{}))
    case Parse.FArr{_, Parse.SKey{}}:
      (Spoil{}, ({==}, Unit{}))
    case Parse.FArr{_, Parse.SColon{}}:
      (Spoil{}, ({==}, Unit{}))
    case Parse.FObj{_, _, Parse.SComma{}}:
      (Spoil{}, ({==}, Unit{}))
    case Parse.FObj{_, _, Parse.SKey{}}:
      (Spoil{}, ({==}, Unit{}))
    case Parse.FObj{_, _, Parse.SColon{}}:
      (Spoil{}, ({==}, Unit{}))

# the character that ends a word inside brackets, by what the word says
def ended(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +cls: Lex.Class,
  +ch: Char,
  val: Maybe<&2, V.Json>,
  +frame: Parse.Frame,
  +below: List<&2, Parse.Frame>
) -> Stepd(pl, more, Read.after(cls, ch, Read.put.word(val, Read.Open{frame}, below)),
    Read.after(cls, ch, Read.put.word(val, Read.Open{frame},
      List.append(&2, Parse.Frame, below, under(pl, more))))):
  match val:
    case Some{+v}:
      after.sub(pl, more, cls, ch, v, frame, below)
    case None{}:
      (Spoil{}, ({==}, Unit{}))

# whether a class is that of a word's characters
def is_word(cls: Lex.Class) -> Bool:  # noqa: L001 only proofs read it
  match cls:
    case Lex.COther{}:
      True{}
    case _:
      False{}

# outside every bracket a word takes its own characters only
def Lone(cls: Lex.Class, ft: Ft) -> Data:  # noqa: L001 only proofs read it
  match ft:
    case Top{}:
      {cls == Lex.COther{} : Lex.Class}
    case Sub{_, _}:
      Unit

# the placed reader in a word
def in.word(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +buf: List<&2, Char>,
  +ft: Ft
) -> {Read.Read{Lex.Word{}, buf, top(pl, ft), rest(pl, more, ft)}
  == placed(pl, more, Going{MWord{}, buf, ft})
    : Read.Read}:
  match ft:
    case Top{}:
      {==}
    case Sub{_, _}:
      {==}

# a character in a word
def word.step(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  cls: Lex.Class,
  +ch: Char,
  +buf: List<&2, Char>,
  ft: Ft,
  ok: Lone(cls, ft)
) -> Stepd(pl, more, Read.in_word(cls, ch, buf, ft.top(ft), ft.more(ft)),
    Read.in_word(cls, ch, buf, top(pl, ft), rest(pl, more, ft))):
  match cls ft:
    case Lex.COther{} +ft:
      (Going{MWord{}, ch <> buf, ft}, ({==}, in.word(pl, more, ch <> buf, ft)))
    case Lex.CPunct{+t} Top{}:
      Empty.absurd(Stepd(pl, more, Read.in_word(Lex.CPunct{t}, ch, buf, Read.Start{}, []),
        Read.in_word(Lex.CPunct{t}, ch, buf, top.of(pl), more)),
          Bools.impossible(Equal.cong(Lex.Class, Bool, c => is_word(c), Lex.CPunct{t}, Lex.COther{}, ok)))
    case Lex.CPunct{+t} Sub{+frame, +below}:
      ended(pl, more, Lex.CPunct{t}, ch, Read.word(Lex.text(buf)), frame, below)
    case Lex.CQuote{} Top{}:
      Empty.absurd(Stepd(pl, more, Read.in_word(Lex.CQuote{}, ch, buf, Read.Start{}, []),
        Read.in_word(Lex.CQuote{}, ch, buf, top.of(pl), more)),
          Bools.impossible(Equal.cong(Lex.Class, Bool, c => is_word(c), Lex.CQuote{}, Lex.COther{}, ok)))
    case Lex.CQuote{} Sub{+frame, +below}:
      ended(pl, more, Lex.CQuote{}, ch, Read.word(Lex.text(buf)), frame, below)
    case Lex.CBack{} Top{}:
      Empty.absurd(Stepd(pl, more, Read.in_word(Lex.CBack{}, ch, buf, Read.Start{}, []),
        Read.in_word(Lex.CBack{}, ch, buf, top.of(pl), more)),
          Bools.impossible(Equal.cong(Lex.Class, Bool, c => is_word(c), Lex.CBack{}, Lex.COther{}, ok)))
    case Lex.CBack{} Sub{+frame, +below}:
      ended(pl, more, Lex.CBack{}, ch, Read.word(Lex.text(buf)), frame, below)
    case Lex.CSpace{} Top{}:
      Empty.absurd(Stepd(pl, more, Read.in_word(Lex.CSpace{}, ch, buf, Read.Start{}, []),
        Read.in_word(Lex.CSpace{}, ch, buf, top.of(pl), more)),
          Bools.impossible(Equal.cong(Lex.Class, Bool, c => is_word(c), Lex.CSpace{}, Lex.COther{}, ok)))
    case Lex.CSpace{} Sub{+frame, +below}:
      ended(pl, more, Lex.CSpace{}, ch, Read.word(Lex.text(buf)), frame, below)

# one character to a reader that goes on
def step(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  f: F,
  +cp: U32,
  safe: Safe(f, cp)
) -> Stepd(pl, more, Read.feed(Chr{cp}, alone(f)), Read.feed(Chr{cp}, placed(pl, more, f))):
  match f:
    case Going{MIdle{}, buf, Top{}}:
      between(pl, more, Read.kind(cp), Chr{cp}, Top{})
    case Going{MIdle{}, buf, Sub{+frame, +below}}:
      between(pl, more, Read.kind(cp), Chr{cp}, Sub{frame, below})
    case Going{MWord{}, +buf, Top{}}:
      word.step(pl, more, Read.kind(cp), Chr{cp}, buf, Top{}, safe)
    case Going{MWord{}, +buf, Sub{+frame, +below}}:
      word.step(pl, more, Read.kind(cp), Chr{cp}, buf, Sub{frame, below}, Unit{})
    case Going{MIn{Str.IStr{}}, +buf, Top{}}:
      in.step(pl, more, Str.IStr{}, buf, Top{}, Chr{cp})
    case Going{MIn{Str.IStr{}}, +buf, Sub{+frame, +below}}:
      in.step(pl, more, Str.IStr{}, buf, Sub{frame, below}, Chr{cp})
    case Going{MIn{Str.IEsc{}}, +buf, Top{}}:
      in.step(pl, more, Str.IEsc{}, buf, Top{}, Chr{cp})
    case Going{MIn{Str.IEsc{}}, +buf, Sub{+frame, +below}}:
      in.step(pl, more, Str.IEsc{}, buf, Sub{frame, below}, Chr{cp})
    case Going{MIn{Str.IUni{+left, +acc}}, +buf, Top{}}:
      in.step(pl, more, Str.IUni{left, acc}, buf, Top{}, Chr{cp})
    case Going{MIn{Str.IUni{+left, +acc}}, +buf, Sub{+frame, +below}}:
      in.step(pl, more, Str.IUni{left, acc}, buf, Sub{frame, below}, Chr{cp})
    case Going{MIn{Str.IHi{+hi}}, +buf, Top{}}:
      in.step(pl, more, Str.IHi{hi}, buf, Top{}, Chr{cp})
    case Going{MIn{Str.IHi{+hi}}, +buf, Sub{+frame, +below}}:
      in.step(pl, more, Str.IHi{hi}, buf, Sub{frame, below}, Chr{cp})
    case Going{MIn{Str.IHiEsc{+hi}}, +buf, Top{}}:
      in.step(pl, more, Str.IHiEsc{hi}, buf, Top{}, Chr{cp})
    case Going{MIn{Str.IHiEsc{+hi}}, +buf, Sub{+frame, +below}}:
      in.step(pl, more, Str.IHiEsc{hi}, buf, Sub{frame, below}, Chr{cp})
    case Going{MIn{Str.ILo{+left, +acc, +hi}}, +buf, Top{}}:
      in.step(pl, more, Str.ILo{left, acc, hi}, buf, Top{}, Chr{cp})
    case Going{MIn{Str.ILo{+left, +acc, +hi}}, +buf, Sub{+frame, +below}}:
      in.step(pl, more, Str.ILo{left, acc, hi}, buf, Sub{frame, below}, Chr{cp})
    case Full{val}:
      Empty.absurd(Stepd(pl, more, Read.feed(Chr{cp}, alone(Full{val})), Read.feed(Chr{cp}, placed(pl, more,
        Full{val}))), safe)
    case Spoil{}:
      spoiled(pl, more, Read.feed(Chr{cp}, Read.bad()), Read.feed(Chr{cp}, Read.bad()),
        %Equal.sym(Lex.Lex, Lex.step(Lex.Bad{}, Lex.classify(Chr{cp}), Chr{cp}, [], []), Lex.Lex{Lex.Bad{}, [], []},
            Str.lex_bad(Lex.classify(Chr{cp}), Chr{cp})) :
          {Read.in_esc(_, Read.Start{}, []) == Read.bad() : Read.Read}
        {==})

# --- one octet ---

# a reader that is inside a text, or has refused
def InText(f: F) -> Data:  # noqa: L001 only proofs read it
  match f:
    case Going{MIn{_}, _, _}:
      Unit
    case Spoil{}:
      Unit
    case _:
      Empty

# what an octet needs of the reader: between characters a word that nothing is
# around takes only its own, and in the middle of one it is inside a text
def Ready(utf: Utf8.Utf, f: F, o: U32) -> Data:  # noqa: L001 only proofs read it
  match utf:
    case Utf8.Whole{}:
      Safe(f, o)
    case _:
      InText(f)

# where both readers stand once a step's characters are in
def Stepped(+pl: Place, +more: List<&2, Parse.Frame>, +f: F, step: Utf8.Step) -> Type:  # noqa: L001 only proofs read it
  match step:
    case Utf8.Step{+chars, _}:
      Stepd(pl, more, Octets.feed(chars, alone(f)), Octets.feed(chars, placed(pl, more, f)))

# a reader that goes on follows itself
def itself(+pl: Place, +more: List<&2, Parse.Frame>, f: F) ->  # noqa: L001,S003
  Follows(pl, more, placed(pl, more, f), f):
  match f:
    case Going{_, _, _}:
      {==}
    case Full{_}:
      {==}
    case Spoil{}:
      Unit{}

# no character
def none(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +f: F
) -> Stepd(pl, more, alone(f), placed(pl, more, f)):
  (f, ({==}, itself(pl, more, f)))

# the U+FFFD of a sequence cut short, in a text
def Lost(+pl: Place, +more: List<&2, Parse.Frame>, +f: F) -> Type:  # noqa: L001 only proofs read it
  &g: F -> InText(g) & {Read.feed(Utf8.lost(), alone(f)) == alone(g) : Read.Read} &
    Follows(pl, more, Read.feed(Utf8.lost(), placed(pl, more, f)), g)

# by where the text stands
def lost(+pl: Place, +more: List<&2, Parse.Frame>, fn: F, text: InText(fn)) -> Lost(pl, more, fn):  # noqa: L001
  match fn:
    case Going{MIn{Str.IStr{}}, +buf, Top{}}:
      (Going{MIn{Str.IStr{}}, Utf8.lost() <> buf, Top{}}, (Unit{}, ({==}, {==})))
    case Going{MIn{Str.IStr{}}, +buf, Sub{+frame, +below}}:
      (Going{MIn{Str.IStr{}}, Utf8.lost() <> buf, Sub{frame, below}}, (Unit{}, ({==}, {==})))
    case Going{MIn{Str.IHi{_}}, +buf, Top{}}:
      (Going{MIn{Str.IStr{}}, Utf8.lost() <> Lex.unicode.lone() <> buf, Top{}}, (Unit{}, ({==}, {==})))
    case Going{MIn{Str.IHi{_}}, +buf, Sub{+frame, +below}}:
      (Going{MIn{Str.IStr{}}, Utf8.lost() <> Lex.unicode.lone() <> buf, Sub{frame, below}}, (Unit{}, ({==}, {==})))
    case Going{MIn{Str.IEsc{}}, +buf, Top{}}:
      (Spoil{}, (Unit{}, ({==}, Unit{})))
    case Going{MIn{Str.IEsc{}}, +buf, Sub{+frame, +below}}:
      (Spoil{}, (Unit{}, ({==}, Unit{})))
    case Going{MIn{Str.IUni{_, _}}, +buf, Top{}}:
      (Spoil{}, (Unit{}, ({==}, Unit{})))
    case Going{MIn{Str.IUni{_, _}}, +buf, Sub{+frame, +below}}:
      (Spoil{}, (Unit{}, ({==}, Unit{})))
    case Going{MIn{Str.IHiEsc{_}}, +buf, Top{}}:
      (Spoil{}, (Unit{}, ({==}, Unit{})))
    case Going{MIn{Str.IHiEsc{_}}, +buf, Sub{+frame, +below}}:
      (Spoil{}, (Unit{}, ({==}, Unit{})))
    case Going{MIn{Str.ILo{_, _, _}}, +buf, Top{}}:
      (Spoil{}, (Unit{}, ({==}, Unit{})))
    case Going{MIn{Str.ILo{_, _, _}}, +buf, Sub{+frame, +below}}:
      (Spoil{}, (Unit{}, ({==}, Unit{})))
    case Spoil{}:
      (Spoil{}, (Unit{}, ({==}, Unit{})))
    case Going{MIdle{}, _, _}:
      Empty.absurd(Lost(pl, more, fn), text)
    case Going{MWord{}, _, _}:
      Empty.absurd(Lost(pl, more, fn), text)
    case Full{_}:
      Empty.absurd(Lost(pl, more, fn), text)

# one character
def one(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +f: F,
  +cp: U32,
  safe: Safe(f, cp)
) -> Stepped(pl, more, f, Utf8.Step{SCon{Chr{cp}, ""}, Utf8.Whole{}}):
  step(pl, more, f, cp, safe)

# what an ASCII character may follow, U+FFFD may too
def safe_lost(f: F, +o: U32, safe: Safe(f, o)) -> Safe(f, 65533):  # noqa: L001 only proofs read it
  match f:
    case Going{MIdle{}, _, _}:
      Unit{}
    case Going{MWord{}, _, Top{}}:
      {==}
    case Going{MWord{}, _, Sub{_, _}}:
      Unit{}
    case Going{MIn{_}, _, _}:
      Unit{}
    case Full{_}:
      safe
    case Spoil{}:
      Unit{}

# a text takes any character
def safe_text(f: F, +cp: U32, text: InText(f)) -> Safe(f, cp):  # noqa: L001 only proofs read it
  match f:
    case Going{MIn{_}, _, _}:
      Unit{}
    case Spoil{}:
      Unit{}
    case Going{MIdle{}, _, _}:
      Empty.absurd(Unit, text)
    case Going{MWord{}, _, Top{}}:
      Empty.absurd({Read.kind(cp) == Lex.COther{} : Lex.Class}, text)
    case Going{MWord{}, _, Sub{_, _}}:
      Unit{}
    case Full{_}:
      text

# the second character, given where the first left the readers
def both.next(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +fn: F,
  +g: F,
  +cp: U32,
  safe: Safe(g, cp),
  lone: {Read.feed(Utf8.lost(), alone(fn)) == alone(g) : Read.Read},
  follows: Follows(pl, more, Read.feed(Utf8.lost(), placed(pl, more, fn)), g)
) -> Stepd(pl, more, Read.feed(Chr{cp}, Read.feed(Utf8.lost(), alone(fn))),
  Read.feed(Chr{cp}, Read.feed(Utf8.lost(), placed(pl, more, fn)))):
  match g:
    case Spoil{}:
      %Equal.sym(Read.Read, Read.feed(Utf8.lost(), alone(fn)), Read.bad(), lone) :
        Stepd(pl, more, Read.feed(Chr{cp}, _), Read.feed(Chr{cp}, Read.feed(Utf8.lost(), placed(pl, more, fn))))
      spoiled(pl, more, Read.feed(Chr{cp}, Read.bad()),
        Read.feed(Chr{cp}, Read.feed(Utf8.lost(), placed(pl, more, fn))),
        %Equal.sym(Lex.Lex, Lex.step(Lex.Bad{}, Lex.classify(Chr{cp}), Chr{cp}, [], []), Lex.Lex{Lex.Bad{}, [], []},
            Str.lex_bad(Lex.classify(Chr{cp}), Chr{cp})) :
          {Read.in_esc(_, Read.Start{}, []) == Read.bad() : Read.Read}
        {==})
    case Going{+m, +buf, +ft}:
      %Equal.sym(Read.Read, Read.feed(Utf8.lost(), alone(fn)), alone(Going{m, buf, ft}), lone) :
        Stepd(pl, more, Read.feed(Chr{cp}, _), Read.feed(Chr{cp}, Read.feed(Utf8.lost(), placed(pl, more, fn))))
      %Equal.sym(Read.Read, Read.feed(Utf8.lost(), placed(pl, more, fn)), placed(pl, more, Going{m, buf, ft}),
        follows) :
        Stepd(pl, more, Read.feed(Chr{cp}, alone(Going{m, buf, ft})), Read.feed(Chr{cp}, _))
      step(pl, more, Going{m, buf, ft}, cp, safe)
    case Full{+val}:
      %Equal.sym(Read.Read, Read.feed(Utf8.lost(), alone(fn)), alone(Full{val}), lone) :
        Stepd(pl, more, Read.feed(Chr{cp}, _), Read.feed(Chr{cp}, Read.feed(Utf8.lost(), placed(pl, more, fn))))
      %Equal.sym(Read.Read, Read.feed(Utf8.lost(), placed(pl, more, fn)), placed(pl, more, Full{val}), follows) :
        Stepd(pl, more, Read.feed(Chr{cp}, alone(Full{val})), Read.feed(Chr{cp}, _))
      step(pl, more, Full{val}, cp, safe)

# the first character's proof, then the second's
def both.of(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +f: F,
  +cp: U32,
  got: Lost(pl, more, f)
) -> Stepped(pl, more, f, Utf8.Step{SCon{Utf8.lost(), SCon{Chr{cp}, ""}}, Utf8.Whole{}}):
  (+g, p1) = got
  (intext, p2) = p1
  (lone, follows) = p2
  both.next(pl, more, f, g, cp, safe_text(g, cp, intext), lone, follows)

# the U+FFFD alone, in a text
def lost.of(
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +f: F,
  +utf: Utf8.Utf,
  got: Lost(pl, more, f)
) -> Stepped(pl, more, f, Utf8.Step{SCon{Utf8.lost(), ""}, utf}):
  (+g, p1) = got
  (intext, p2) = p1
  (lone, follows) = p2
  (g, (lone, follows))

# an octet between characters
def step_lead(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +f: F,
  +o: U32,
  ld: Utf8.Lead,
  safe: Safe(f, o)
) -> Stepped(pl, more, f, Utf8.step.lead(o, ld)):
  match ld:
    case Utf8.Ascii{}:
      one(pl, more, f, o, safe)
    case Utf8.Stray{}:
      one(pl, more, f, 65533, safe_lost(f, o, safe))
    case Utf8.Opens{_, _, _, _}:
      none(pl, more, f)

# the same after a sequence cut short, in a text
def step_cut(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +f: F,
  +o: U32,
  ld: Utf8.Lead,
  text: InText(f)
) -> Stepped(pl, more, f, Utf8.step.cut(Utf8.step.lead(o, ld))):
  match ld:
    case Utf8.Ascii{}:
      both.of(pl, more, f, o, lost(pl, more, f, text))
    case Utf8.Stray{}:
      both.of(pl, more, f, 65533, lost(pl, more, f, text))
    case Utf8.Opens{cp, left, lo, hi}:
      lost.of(pl, more, f, Utf8.Part{cp, left, lo, hi}, lost(pl, more, f, text))

# an octet that goes on with a sequence
def step_more(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +f: F,
  +cp: U32,
  left: Nat,
  text: InText(f)
) -> Stepped(pl, more, f, Utf8.step.more(cp, left)):
  match left:
    case 0n:
      one(pl, more, f, cp, safe_text(f, cp, text))
    case 1n+_:
      none(pl, more, f)

# an octet in a sequence, by whether it fits
def step_part(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +f: F,
  fits: Bool,
  +cp: U32,
  +left: Nat,
  +o: U32,
  text: InText(f)
) -> Stepped(pl, more, f, Utf8.step.part(fits, cp, left, o)):
  match fits:
    case True{}:
      step_more(pl, more, f, Utf8.add(cp, o), left, text)
    case False{}:
      step_cut(pl, more, f, o, Utf8.lead(o), text)

# one octet, from wherever the decoding stands
def octet(  # noqa: L001 only proofs read it
  +pl: Place,
  +more: List<&2, Parse.Frame>,
  +f: F,
  utf: Utf8.Utf,
  +o: U32,
  ready: Ready(utf, f, o)
) -> Stepped(pl, more, f, Utf8.step(utf, o)):
  match utf:
    case Utf8.Whole{}:
      step_lead(pl, more, f, o, Utf8.lead(o), ready)
    case Utf8.Part{cp, left, +lo, +hi}:
      step_part(pl, more, f, Bool.and(U32.is_le(lo, o), U32.is_le(o, hi)), cp, left, o, ready)
