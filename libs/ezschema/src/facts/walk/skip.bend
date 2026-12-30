# A value the walk skips is one the reader reads there: its octets take the
# reader from a place for a value to the same place with that value in it.
import Base
import ezjson@1.13.0.0/src/lex.bend as Lex
import ezjson@1.13.0.0/src/octets.bend as Octets
import ezjson@1.13.0.0/src/parse.bend as Parse
import ezjson@1.13.0.0/src/read.bend as Read
import ezjson@1.13.0.0/src/utf8.bend as Utf8
import ezjson@1.13.0.0/src/value.bend as V
import ezjson@1.13.0.0/src/facts/octets.bend as Facts
import ezjson@1.13.0.0/src/facts/octets/held.bend as Held
import ../../walk.bend as Walk
import ../../facts/bools.bend as Bools
import ./reader.bend as R
import ./strings.bend as Str
import ./frame.bend as F
import ./words.bend as W
import ./texts.bend as T

# --- what a skipped value comes to ---

# a reader that hasn't refused
def Live(f: F.F) -> Data:  # noqa: L001 only proofs read it
  match f:
    case F.Spoil{}:
      Empty
    case _:
      Unit

# the reader has put some value where it was to stand, and is past its octets
def Placed(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +before: Maybe<&2, V.Json>,
  +l: Nat,
  +a: U32
) -> Type:
  &val: V.Json -> {before == R.over(Read.put(val, F.top.of(pl), more), R.view(tree, l, a)) : Maybe<&2, V.Json>}

# when the walk took the value: the reader hadn't refused, and has put the value
# where it was to stand
def Took(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +f: F.F,
  +before: Maybe<&2, V.Json>,
  +l: Nat,
  +a: U32,
  ok: Bool
) -> Type:
  match ok:
    case False{}:
      Unit
    case True{}:
      Live(f) & Placed(tree, pl, more, before, l, a)

# the words are as they were, and what was taken is so
def Skips(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +f: F.F,
  +before: Maybe<&2, V.Json>,
  out: Walk.Past
) -> Type:
  match out:
    case Walk.Past{Walk.Cur{words, +l, +a}, ok}:
      {words == Held.held(tree) : Array<U32>} & Took(tree, pl, more, f, before, l, a, ok)

# the loop from a place, with a lone reader
def Loop(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +utf: Utf8.Utf,
  +f: F.F
) -> Type:
  Skips(tree, pl, more, f, T.overu(F.placed(pl, more, f), utf, R.view(tree, left, at)),
    Walk.skip.go(left, Walk.Going{Walk.Skip{Held.held(tree), at, utf, F.alone(f), Walk.stand(utf, F.alone(f))}}))

# --- a refused reader ---

# by the character
def one_bad(ch: Char) -> {Read.feed(ch, Read.bad()) == Read.bad() : Read.Read}:
  match ch:
    case Chr{+cp}:
      %Equal.sym(Lex.Lex, Lex.step(Lex.Bad{}, Lex.classify(Chr{cp}), Chr{cp}, [], []), Lex.Lex{Lex.Bad{}, [], []},
          Str.lex_bad(Lex.classify(Chr{cp}), Chr{cp})) :
        {Read.in_esc(_, Read.Start{}, []) == Read.bad() : Read.Read}
      {==}

# nothing comes back from it
def fed_bad(txt: String) -> {Octets.feed(txt, Read.bad()) == Read.bad() : Read.Read}:
  match txt:
    case SNil{}:
      {==}
    case SCon{ch, rest}:
      %Equal.sym(Read.Read, Read.feed(ch, Read.bad()), Read.bad(), one_bad(ch)) :
        {Octets.feed(rest, _) == Read.bad() : Read.Read}
      fed_bad(rest)

# whether a reader has refused
def refused(rd: Read.Read) -> Bool:  # noqa: L001 only proofs read it
  match rd:
    case Read.Read{Lex.Bad{}, _, _, _}:
      True{}
    case _:
      False{}

# a lone reader that stands as a refused one has not stayed live
def not_live(g: F.F, live: Live(g), eqn: {F.alone(g) == Read.bad() : Read.Read}) -> Empty:  # noqa: L001
  match g:
    case F.Spoil{}:
      live
    case F.Full{val}:
      Bools.impossible(Equal.cong(Read.Read, Bool, rd => refused(rd), F.alone(F.Full{val}), Read.bad(), eqn))
    case F.Going{F.MIdle{}, buf, ft}:
      Bools.impossible(Equal.cong(Read.Read, Bool, rd => refused(rd), F.alone(F.Going{F.MIdle{}, buf, ft}),
        Read.bad(), eqn))
    case F.Going{F.MWord{}, buf, ft}:
      Bools.impossible(Equal.cong(Read.Read, Bool, rd => refused(rd), F.alone(F.Going{F.MWord{}, buf, ft}),
        Read.bad(), eqn))
    case F.Going{F.MIn{Str.IStr{}}, buf, ft}:
      Bools.impossible(Equal.cong(Read.Read, Bool, rd => refused(rd), F.alone(F.Going{F.MIn{Str.IStr{}}, buf, ft}),
        Read.bad(), eqn))
    case F.Going{F.MIn{Str.IEsc{}}, buf, ft}:
      Bools.impossible(Equal.cong(Read.Read, Bool, rd => refused(rd), F.alone(F.Going{F.MIn{Str.IEsc{}}, buf, ft}),
        Read.bad(), eqn))
    case F.Going{F.MIn{Str.IUni{x, y}}, buf, ft}:
      Bools.impossible(Equal.cong(Read.Read, Bool, rd => refused(rd),
        F.alone(F.Going{F.MIn{Str.IUni{x, y}}, buf, ft}), Read.bad(), eqn))
    case F.Going{F.MIn{Str.IHi{x}}, buf, ft}:
      Bools.impossible(Equal.cong(Read.Read, Bool, rd => refused(rd), F.alone(F.Going{F.MIn{Str.IHi{x}}, buf, ft}),
        Read.bad(), eqn))
    case F.Going{F.MIn{Str.IHiEsc{x}}, buf, ft}:
      Bools.impossible(Equal.cong(Read.Read, Bool, rd => refused(rd),
        F.alone(F.Going{F.MIn{Str.IHiEsc{x}}, buf, ft}), Read.bad(), eqn))
    case F.Going{F.MIn{Str.ILo{x, y, z}}, buf, ft}:
      Bools.impossible(Equal.cong(Read.Read, Bool, rd => refused(rd),
        F.alone(F.Going{F.MIn{Str.ILo{x, y, z}}, buf, ft}), Read.bad(), eqn))

# --- the end of a word, and of the text ---

# a value put into brackets leaves them open
def sub_open(
  +val: V.Json,
  frame: Parse.Frame,
  +below: List<&2, Parse.Frame>
) -> {Read.finish(Read.put(val, Read.Open{frame}, below)) == None{} : Maybe<&2, V.Json>}:
  match frame:
    case Parse.FArr{_, Parse.SValue{}}:
      {==}
    case Parse.FArr{_, Parse.SComma{}}:
      {==}
    case Parse.FArr{_, Parse.SKey{}}:
      {==}
    case Parse.FArr{_, Parse.SColon{}}:
      {==}
    case Parse.FObj{_, _, Parse.SValue{}}:
      {==}
    case Parse.FObj{_, _, Parse.SComma{}}:
      {==}
    case Parse.FObj{_, _, Parse.SKey{}}:
      {==}
    case Parse.FObj{_, _, Parse.SColon{}}:
      {==}

# so a word inside them is no whole value
def word_open(
  val: Maybe<&2, V.Json>,
  +frame: Parse.Frame,
  +below: List<&2, Parse.Frame>
) -> {Read.finish(Read.put.word(val, Read.Open{frame}, below)) == None{} : Maybe<&2, V.Json>}:
  match val:
    case None{}:
      {==}
    case Some{v}:
      sub_open(v, frame, below)

# a word nothing is around ends the value when it says one: the reader has it
def word_value(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +buf: List<&2, Char>,
  +l: Nat,
  +a: U32,
  +before: Maybe<&2, V.Json>,
  stops: W.Stops(R.view(tree, l, a)),
  val: Maybe<&2, V.Json>,
  e: {Read.word(Lex.text(buf)) == val : Maybe<&2, V.Json>},
  was: {before == R.over(Read.Read{Lex.Word{}, buf, F.top.of(pl), more},  # noqa: S003
    R.view(tree, l, a)) : Maybe<&2, V.Json>}
) -> Took(tree, pl, more, F.Going{F.MWord{}, buf, F.Top{}}, before, l, a,
  Walk.finishes(Read.finish(Read.put.word(val, Read.Start{}, [])))):
  match val:
    case None{}:
      Unit{}
    case Some{+v}:
      (Unit{}, (v, Equal.trans(Maybe<&2, V.Json>, before,
        R.over(Read.Read{Lex.Word{}, buf, F.top.of(pl), more}, R.view(tree, l, a)),
        R.over(Read.put(v, F.top.of(pl), more), R.view(tree, l, a)), was,
        W.word_end(buf, v, e, R.view(tree, l, a), stops, F.top.of(pl), more))))

# whether the lone reader's value is whole when no more of it comes, by how it
# stands
def over_here(  # noqa: L001,S010 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  f: F.F,
  +l: Nat,
  +a: U32,
  stops: W.Stops(R.view(tree, l, a))
) -> Took(tree, pl, more, f, R.over(F.placed(pl, more, f), R.view(tree, l, a)), l, a,
  Walk.finishes(Read.finish.word(F.alone(f)))):
  match f:
    case F.Going{F.MWord{}, +buf, F.Top{}}:
      word_value(tree, pl, more, buf, l, a, R.over(Read.Read{Lex.Word{}, buf, F.top.of(pl), more},
        R.view(tree, l, a)), stops, Read.word(Lex.text(buf)), {==}, {==})
    case F.Going{F.MWord{}, +buf, F.Sub{+frame, +below}}:
      %Equal.sym(Maybe<&2, V.Json>, Read.finish(Read.put.word(Read.word(Lex.text(buf)), Read.Open{frame}, below)),
          None{}, word_open(Read.word(Lex.text(buf)), frame, below)) :
        Took(tree, pl, more, F.Going{F.MWord{}, buf, F.Sub{frame, below}},
          R.over(F.placed(pl, more, F.Going{F.MWord{}, buf, F.Sub{frame, below}}), R.view(tree, l, a)), l, a,
          Walk.finishes(_))
      Unit{}
    case F.Going{F.MIdle{}, _, F.Top{}}:
      Unit{}
    case F.Going{F.MIdle{}, _, F.Sub{_, _}}:
      Unit{}
    case F.Going{F.MIn{Str.IStr{}}, _, _}:
      Unit{}
    case F.Going{F.MIn{Str.IEsc{}}, _, _}:
      Unit{}
    case F.Going{F.MIn{Str.IUni{_, _}}, _, _}:
      Unit{}
    case F.Going{F.MIn{Str.IHi{_}}, _, _}:
      Unit{}
    case F.Going{F.MIn{Str.IHiEsc{_}}, _, _}:
      Unit{}
    case F.Going{F.MIn{Str.ILo{_, _, _}}, _, _}:
      Unit{}
    case F.Full{+val}:
      (Unit{}, (val, {==}))
    case F.Spoil{}:
      Unit{}

# --- octet by octet ---

# what an octet left, as the loop takes it
def turned(
  -words: Array<U32>,
  +left: Nat,
  +at: U32,
  +utf: Utf8.Utf,
  rd: Read.Read
) -> {Walk.skip.turn(Octets.Here{words, left, at, utf, rd})
  == Walk.Skip{words, at, utf, rd, Walk.stand(utf, rd)}
    : Walk.Skip}:
  match rd:
    case Read.Read{_, _, _, _}:
      {==}

# a reader that stayed live is the one that follows
def follow_live(
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  -two: Read.Read,
  g: F.F,
  live: Live(g),
  follows: F.Follows(pl, more, two, g)
) -> {two == F.placed(pl, more, g) : Read.Read}:
  match g:
    case F.Spoil{}:
      Empty.absurd({two == F.placed(pl, more, F.Spoil{}) : Read.Read}, live)
    case F.Full{_}:
      follows
    case F.Going{_, _, _}:
      follows

# one that stays live after some characters was live before them
def live_before(  # noqa: L001 only proofs read it
  f: F.F,
  +g: F.F,
  +chars: String,
  live: Live(g),
  lone: {Octets.feed(chars, F.alone(f)) == F.alone(g) : Read.Read}
) -> Live(f):
  match f:
    case F.Spoil{}:
      not_live(g, live, Equal.trans(Read.Read, F.alone(g), Octets.feed(chars, Read.bad()), Read.bad(),
        Equal.sym(Read.Read, Octets.feed(chars, Read.bad()), F.alone(g), lone), fed_bad(chars)))
    case F.Full{_}:
      Unit{}
    case F.Going{_, _, _}:
      Unit{}

# what was taken after an octet was taken from before it
def carry(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +f: F.F,
  +g: F.F,
  +chars: String,
  +before: Maybe<&2, V.Json>,
  +after: Maybe<&2, V.Json>,
  +l: Nat,
  +a: U32,
  ok: Bool,
  same: @live: Live(g) -> {before == after : Maybe<&2, V.Json>},
  lone: {Octets.feed(chars, F.alone(f)) == F.alone(g) : Read.Read},
  got: Took(tree, pl, more, g, after, l, a, ok)
) -> Took(tree, pl, more, f, before, l, a, ok):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      (+live, p1) = got
      (val, eq) = p1
      (live_before(f, g, chars, live, lone), (val, Equal.trans(Maybe<&2, V.Json>, before, after,
        R.over(Read.put(val, F.top.of(pl), more), R.view(tree, l, a)), same(live), eq)))

# the same, of the whole of what came back
def carried(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +f: F.F,
  +g: F.F,
  +chars: String,
  +before: Maybe<&2, V.Json>,
  +after: Maybe<&2, V.Json>,
  same: @live: Live(g) -> {before == after : Maybe<&2, V.Json>},
  lone: {Octets.feed(chars, F.alone(f)) == F.alone(g) : Read.Read},
  out: Walk.Past,
  got: Skips(tree, pl, more, g, after, out)
) -> Skips(tree, pl, more, f, before, out):
  match out:
    case Walk.Past{Walk.Cur{words, +l, +a}, +ok}:
      (held, took) = got
      (held, carry(tree, pl, more, f, g, chars, before, after, l, a, ok, same, lone, took))

# one more octet, given what it does to both readers and the loop's claim after
def fed(  # noqa: L001,S009,S010 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +utf: Utf8.Utf,
  +fn: F.F,
  step: Utf8.Step,
  e: {Utf8.step(utf, Held.octet(tree, at)) == step : Utf8.Step},
  stepped: F.Stepped(pl, more, fn, step),
  ih: @ggx: F.F -> @u: Utf8.Utf -> Loop(tree, pl, more, left, U32.add(at, 1), u, ggx)
) -> Skips(tree, pl, more, fn, T.overu(F.placed(pl, more, fn), utf, R.view(tree, 1n+left, at)),
  Walk.skip.go(left, Walk.Going{Walk.skip.turn(Octets.one.fed(step, Held.held(tree), left,
    U32.add(at, 1),
    F.alone(fn)))})):
  match step:
    case Utf8.Step{+chars, +next}:
      (+ggx, p1) = stepped
      (+lone, follows) = p1
      +o = Held.octet(tree, at)
      +rest = R.view(tree, left, U32.add(at, 1))
      +two = {Octets.feed(chars, F.placed(pl, more, fn)) : Read.Read}
      +before = {T.overu(F.placed(pl, more, fn), utf, o <> rest) : Maybe<&2, V.Json>}
      +fed_eq = {Equal.trans(Maybe<&2, V.Json>, before, Read.run(chars ++ Utf8.text.go(rest, next),
          F.placed(pl, more, fn)), T.overu(two, next, rest),
        Equal.cong(String, Maybe<&2, V.Json>, x => Read.run(x, F.placed(pl, more, fn)), Utf8.text.go(o <> rest, utf),
          chars ++ Utf8.text.go(rest, next), Facts.text_step(o, rest, utf, chars, next, e)),
        Facts.run_append(chars, Utf8.text.go(rest, next), F.placed(pl, more, fn)))
        : {before == T.overu(two, next, rest) : Maybe<&2, V.Json>}}
      %Equal.sym(Read.Read, Octets.feed(chars, F.alone(fn)), F.alone(ggx), lone) :
        Skips(tree, pl, more, fn, before,
          Walk.skip.go(left, Walk.Going{Walk.skip.turn(Octets.Here{Held.held(tree), left, U32.add(at, 1), next, _})}))
      %Equal.sym(Walk.Skip,
          Walk.skip.turn(Octets.Here{Held.held(tree), left, U32.add(at, 1), next, F.alone(ggx)}),
          Walk.Skip{Held.held(tree), U32.add(at, 1), next, F.alone(ggx), Walk.stand(next, F.alone(ggx))},
          turned(Held.held(tree), left, U32.add(at, 1), next, F.alone(ggx))) :
        Skips(tree, pl, more, fn, before, Walk.skip.go(left, Walk.Going{_}))
      carried(tree, pl, more, fn, ggx, chars, before, T.overu(F.placed(pl, more, ggx), next, rest),
        live => Equal.trans(Maybe<&2, V.Json>, before, T.overu(two, next, rest),
          T.overu(F.placed(pl, more, ggx), next, rest), fed_eq,
          Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => T.overu(rd, next, rest), two, F.placed(pl, more, ggx),
            follow_live(pl, more, two, ggx, live, follows))),
        lone,
        Walk.skip.go(left, Walk.Going{Walk.Skip{Held.held(tree), U32.add(at, 1), next, F.alone(ggx),
          Walk.stand(next, F.alone(ggx))}}),
        ih(ggx, next))

# an octet that the lone reader takes
def taken(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +utf: Utf8.Utf,
  +f: F.F,
  ready: F.Ready(utf, f, Held.octet(tree, at)),
  ih: @g: F.F -> @u: Utf8.Utf -> Loop(tree, pl, more, left, U32.add(at, 1), u, g)
) -> Skips(tree, pl, more, f, T.overu(F.placed(pl, more, f), utf, R.view(tree, 1n+left, at)),
  Walk.skip.go(left, Walk.Going{Walk.skip.turn(Octets.one(Octets.peek(Held.held(tree), at), left, at,
    utf,
    F.alone(f)))})):
  +o = Held.octet(tree, at)
  %Held.peek_same(tree, at) :
    Skips(tree, pl, more, f, T.overu(F.placed(pl, more, f), utf, R.view(tree, 1n+left, at)),
      Walk.skip.go(left, Walk.Going{Walk.skip.turn(Octets.one(_, left, at, utf, F.alone(f)))}))
  fed(tree, pl, more, left, at, utf, f, Utf8.step(utf, o), {==}, F.octet(pl, more, f, utf, o, ready), ih)

# a value that is over is what the loop gives, whatever is left
def over_now(left: Nat, -past: Walk.Past) -> {Walk.skip.go(left, Walk.Ended{past})  # noqa: S003
  == past : Walk.Past}:
  match left:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the reader ends the word at this place
def ended_here(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +buf: List<&2, Char>,
  stops: W.Stops(R.view(tree, 1n+left, at))
) -> Skips(tree, pl, more, F.Going{F.MWord{}, buf, F.Top{}},
  T.overu(F.placed(pl, more, F.Going{F.MWord{}, buf, F.Top{}}), Utf8.Whole{},
    R.view(tree, 1n+left, at)),
  Walk.skip.go(left, Walk.Ended{Walk.Past{Walk.Cur{Held.held(tree), 1n+left, at},
    Walk.finishes(Read.finish.word(F.alone(F.Going{F.MWord{}, buf, F.Top{}})))}})):
  %Equal.sym(Walk.Past,
      Walk.skip.go(left, Walk.Ended{Walk.Past{Walk.Cur{Held.held(tree), 1n+left, at},
        Walk.finishes(Read.finish.word(F.alone(F.Going{F.MWord{}, buf, F.Top{}})))}}),
      Walk.Past{Walk.Cur{Held.held(tree), 1n+left, at},
        Walk.finishes(Read.finish.word(F.alone(F.Going{F.MWord{}, buf, F.Top{}})))},
      over_now(left, Walk.Past{Walk.Cur{Held.held(tree), 1n+left, at},
        Walk.finishes(Read.finish.word(F.alone(F.Going{F.MWord{}, buf, F.Top{}})))})) :
    Skips(tree, pl, more, F.Going{F.MWord{}, buf, F.Top{}},
      T.overu(F.placed(pl, more, F.Going{F.MWord{}, buf, F.Top{}}), Utf8.Whole{}, R.view(tree, 1n+left, at)), _)
  ({==}, over_here(tree, pl, more, F.Going{F.MWord{}, buf, F.Top{}}, 1n+left, at, stops))

# in a word nothing is around, by whether the octet is one of its characters
def in_word(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +buf: List<&2, Char>,
  cls: Lex.Class,
  eqn: {Read.kind(Held.octet(tree, at)) == cls : Lex.Class},
  ih: @g: F.F -> @u: Utf8.Utf -> Loop(tree, pl, more, left, U32.add(at, 1), u, g)
) -> Skips(tree, pl, more, F.Going{F.MWord{}, buf, F.Top{}},
  T.overu(F.placed(pl, more, F.Going{F.MWord{}, buf, F.Top{}}), Utf8.Whole{},
    R.view(tree, 1n+left, at)),
  Walk.skip.go(left, Walk.skip.ending(Walk.Ending{Held.held(tree), Held.octet(tree, at),
    Walk.ends(Utf8.Whole{}, cls)},
    left, at, Utf8.Whole{}, F.alone(F.Going{F.MWord{}, buf, F.Top{}})))):
  match cls:
    case Lex.COther{}:
      +o = Held.octet(tree, at)
      fed(tree, pl, more, left, at, Utf8.Whole{}, F.Going{F.MWord{}, buf, F.Top{}}, Utf8.step(Utf8.Whole{}, o), {==},
        F.octet(pl, more, F.Going{F.MWord{}, buf, F.Top{}}, Utf8.Whole{}, o, eqn), ih)
    case Lex.CPunct{t}:
      ended_here(tree, pl, more, left, at, buf,
        %Equal.sym(Lex.Class, Read.kind(Held.octet(tree, at)), Lex.CPunct{t}, eqn) : {R.delim(_) == True{} : Bool}
        {==})
    case Lex.CQuote{}:
      ended_here(tree, pl, more, left, at, buf,
        %Equal.sym(Lex.Class, Read.kind(Held.octet(tree, at)), Lex.CQuote{}, eqn) : {R.delim(_) == True{} : Bool}
        {==})
    case Lex.CBack{}:
      ended_here(tree, pl, more, left, at, buf,
        %Equal.sym(Lex.Class, Read.kind(Held.octet(tree, at)), Lex.CBack{}, eqn) : {R.delim(_) == True{} : Bool}
        {==})
    case Lex.CSpace{}:
      ended_here(tree, pl, more, left, at, buf,
        %Equal.sym(Lex.Class, Read.kind(Held.octet(tree, at)), Lex.CSpace{}, eqn) : {R.delim(_) == True{} : Bool}
        {==})

# the loop from a place, by induction on what is left
def loop(  # noqa: L001,S010 only proofs read it
  left: Nat,
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +at: U32,
  utf: Utf8.Utf,
  f: F.F
) -> Loop(tree, pl, more, left, at, utf, f):
  match left utf f:
    case 0n Utf8.Whole{} F.Going{F.MIdle{}, +buf, F.Top{}}:
      ({==}, over_here(tree, pl, more, F.Going{F.MIdle{}, buf, F.Top{}}, 0n, at, Unit{}))
    case 1n+(+n) Utf8.Whole{} F.Going{F.MIdle{}, +buf, F.Top{}}:
      taken(tree, pl, more, n, at, Utf8.Whole{}, F.Going{F.MIdle{}, buf, F.Top{}}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Whole{} F.Going{F.MIdle{}, +buf, F.Sub{+frame, +below}}:
      ({==}, over_here(tree, pl, more, F.Going{F.MIdle{}, buf, F.Sub{frame, below}}, 0n, at, Unit{}))
    case 1n+(+n) Utf8.Whole{} F.Going{F.MIdle{}, +buf, F.Sub{+frame, +below}}:
      taken(tree, pl, more, n, at, Utf8.Whole{}, F.Going{F.MIdle{}, buf, F.Sub{frame, below}}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Whole{} F.Going{F.MWord{}, +buf, F.Top{}}:
      ({==}, over_here(tree, pl, more, F.Going{F.MWord{}, buf, F.Top{}}, 0n, at, Unit{}))
    case 1n+(+n) Utf8.Whole{} F.Going{F.MWord{}, +buf, F.Top{}}:
      %Held.peek_same(tree, at) :
        Skips(tree, pl, more, F.Going{F.MWord{}, buf, F.Top{}},
          T.overu(F.placed(pl, more, F.Going{F.MWord{}, buf, F.Top{}}), Utf8.Whole{}, R.view(tree, 1n+n, at)),
          Walk.skip.go(n, Walk.skip.ending(Walk.ending(_, Utf8.Whole{}), n, at, Utf8.Whole{},
            F.alone(F.Going{F.MWord{}, buf, F.Top{}}))))
      in_word(tree, pl, more, n, at, buf, Read.kind(Held.octet(tree, at)), {==},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Whole{} F.Going{F.MWord{}, +buf, F.Sub{+frame, +below}}:
      ({==}, over_here(tree, pl, more, F.Going{F.MWord{}, buf, F.Sub{frame, below}}, 0n, at, Unit{}))
    case 1n+(+n) Utf8.Whole{} F.Going{F.MWord{}, +buf, F.Sub{+frame, +below}}:
      taken(tree, pl, more, n, at, Utf8.Whole{}, F.Going{F.MWord{}, buf, F.Sub{frame, below}}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Whole{} F.Going{F.MIn{Str.IStr{}}, +buf, +ft}:
      ({==}, over_here(tree, pl, more, F.Going{F.MIn{Str.IStr{}}, buf, ft}, 0n, at, Unit{}))
    case 1n+(+n) Utf8.Whole{} F.Going{F.MIn{Str.IStr{}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Whole{}, F.Going{F.MIn{Str.IStr{}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Whole{} F.Going{F.MIn{Str.IEsc{}}, +buf, +ft}:
      ({==}, over_here(tree, pl, more, F.Going{F.MIn{Str.IEsc{}}, buf, ft}, 0n, at, Unit{}))
    case 1n+(+n) Utf8.Whole{} F.Going{F.MIn{Str.IEsc{}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Whole{}, F.Going{F.MIn{Str.IEsc{}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Whole{} F.Going{F.MIn{Str.IUni{+x, +y}}, +buf, +ft}:
      ({==}, over_here(tree, pl, more, F.Going{F.MIn{Str.IUni{x, y}}, buf, ft}, 0n, at, Unit{}))
    case 1n+(+n) Utf8.Whole{} F.Going{F.MIn{Str.IUni{+x, +y}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Whole{}, F.Going{F.MIn{Str.IUni{x, y}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Whole{} F.Going{F.MIn{Str.IHi{+x}}, +buf, +ft}:
      ({==}, over_here(tree, pl, more, F.Going{F.MIn{Str.IHi{x}}, buf, ft}, 0n, at, Unit{}))
    case 1n+(+n) Utf8.Whole{} F.Going{F.MIn{Str.IHi{+x}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Whole{}, F.Going{F.MIn{Str.IHi{x}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Whole{} F.Going{F.MIn{Str.IHiEsc{+x}}, +buf, +ft}:
      ({==}, over_here(tree, pl, more, F.Going{F.MIn{Str.IHiEsc{x}}, buf, ft}, 0n, at, Unit{}))
    case 1n+(+n) Utf8.Whole{} F.Going{F.MIn{Str.IHiEsc{+x}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Whole{}, F.Going{F.MIn{Str.IHiEsc{x}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Whole{} F.Going{F.MIn{Str.ILo{+x, +y, +z}}, +buf, +ft}:
      ({==}, over_here(tree, pl, more, F.Going{F.MIn{Str.ILo{x, y, z}}, buf, ft}, 0n, at, Unit{}))
    case 1n+(+n) Utf8.Whole{} F.Going{F.MIn{Str.ILo{+x, +y, +z}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Whole{}, F.Going{F.MIn{Str.ILo{x, y, z}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case _ Utf8.Whole{} F.Full{+val}:
      ({==}, (Unit{}, (val, {==})))
    case _ Utf8.Whole{} F.Spoil{}:
      ({==}, Unit{})
    case _ Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIdle{}, +buf, F.Top{}}:
      ({==}, Unit{})
    case _ Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIdle{}, +buf, F.Sub{+frame, +below}}:
      ({==}, Unit{})
    case _ Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MWord{}, +buf, F.Top{}}:
      ({==}, Unit{})
    case _ Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MWord{}, +buf, F.Sub{+frame, +below}}:
      ({==}, Unit{})
    case 0n Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.IStr{}}, +buf, +ft}:
      ({==}, Unit{})
    case 1n+(+n) Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.IStr{}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Part{cp, rem, lo, hi}, F.Going{F.MIn{Str.IStr{}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.IEsc{}}, +buf, +ft}:
      ({==}, Unit{})
    case 1n+(+n) Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.IEsc{}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Part{cp, rem, lo, hi}, F.Going{F.MIn{Str.IEsc{}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.IUni{+x, +y}}, +buf, +ft}:
      ({==}, Unit{})
    case 1n+(+n) Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.IUni{+x, +y}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Part{cp, rem, lo, hi}, F.Going{F.MIn{Str.IUni{x, y}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.IHi{+x}}, +buf, +ft}:
      ({==}, Unit{})
    case 1n+(+n) Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.IHi{+x}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Part{cp, rem, lo, hi}, F.Going{F.MIn{Str.IHi{x}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.IHiEsc{+x}}, +buf, +ft}:
      ({==}, Unit{})
    case 1n+(+n) Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.IHiEsc{+x}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Part{cp, rem, lo, hi}, F.Going{F.MIn{Str.IHiEsc{x}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case 0n Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.ILo{+x, +y, +z}}, +buf, +ft}:
      ({==}, Unit{})
    case 1n+(+n) Utf8.Part{+cp, +rem, +lo, +hi} F.Going{F.MIn{Str.ILo{+x, +y, +z}}, +buf, +ft}:
      taken(tree, pl, more, n, at, Utf8.Part{cp, rem, lo, hi}, F.Going{F.MIn{Str.ILo{x, y, z}}, buf, ft}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))
    case _ Utf8.Part{+cp, +rem, +lo, +hi} F.Full{+val}:
      ({==}, Unit{})
    case 0n Utf8.Part{+cp, +rem, +lo, +hi} F.Spoil{}:
      ({==}, Unit{})
    case 1n+(+n) Utf8.Part{+cp, +rem, +lo, +hi} F.Spoil{}:
      taken(tree, pl, more, n, at, Utf8.Part{cp, rem, lo, hi}, F.Spoil{}, Unit{},
        t => u => loop(n, tree, pl, more, U32.add(at, 1), u, t))

# a value skipped from a place is one the reader reads there
def value(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +pl: F.Place,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32
) -> Skips(tree, pl, more, F.Going{F.MIdle{}, [], F.Top{}},
    T.overu(F.placed(pl, more, F.Going{F.MIdle{}, [], F.Top{}}), Utf8.Whole{},
      R.view(tree, left, at)),
    Walk.skip.value(Walk.Cur{Held.held(tree), left, at})):
  loop(left, tree, pl, more, at, Utf8.Whole{}, F.Going{F.MIdle{}, [], F.Top{}})
