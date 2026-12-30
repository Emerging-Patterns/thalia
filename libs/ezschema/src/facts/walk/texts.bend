# A text as the walk reads it is the text the reader reads: the plain run copied
# at once, and from an escape or an octet above 127 on, octet by octet.
import Base
import ezjson@1.14.0.0/src/lex.bend as Lex
import ezjson@1.14.0.0/src/octets.bend as Octets
import ezjson@1.14.0.0/src/parse.bend as Parse
import ezjson@1.14.0.0/src/read.bend as Read
import ezjson@1.14.0.0/src/utf8.bend as Utf8
import ezjson@1.14.0.0/src/value.bend as V
import ../../walk.bend as Walk
import ../../facts/bools.bend as Bools
import ezjson@1.14.0.0/src/facts/octets.bend as Facts
import ezjson@1.14.0.0/src/facts/octets/held.bend as Held
import ./reader.bend as R
import ./strings.bend as Str

# --- what a text read comes to ---

# the reader over some octets, from where the decoding stands
def overu(rd: Read.Read, utf: Utf8.Utf, octets: List<&2, U32>) -> Maybe<&2, V.Json>:  # noqa: L001 only proofs read it
  Read.run(Utf8.text.go(octets, utf), rd)

# of the value there was, when there was one
def Got(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +before: Maybe<&2, V.Json>,
  +left: Nat,
  +at: U32,
  got: Maybe<&2, String>
) -> Type:
  match got:
    case Some{txt}:
      {before == R.over(Read.put.str(txt, top, more), R.view(tree, left, at)) : Maybe<&2, V.Json>}
    case None{}:
      Unit

# the words are as they were, and a text read is where the reader now has it
def Texted(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +before: Maybe<&2, V.Json>,
  out: Walk.Out<String>
) -> Type:
  match out:
    case Walk.Out{Walk.Cur{words, +left, +at}, got}:
      {words == Held.held(tree) : Array<U32>} & Got(tree, top, more, before, left, at, got)

# a text read from an equal place before
def moved(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +one: Maybe<&2, V.Json>,
  +two: Maybe<&2, V.Json>,
  -out: Walk.Out<String>,
  same: {one == two : Maybe<&2, V.Json>},
  got: Texted(tree, top, more, two, out)
) -> Texted(tree, top, more, one, out):
  %Equal.sym(Maybe<&2, V.Json>, one, two, same) : Texted(tree, top, more, _, out)
  got

# --- octet by octet ---

# the reader's mode
def mode(rd: Read.Read) -> Lex.Mode:  # noqa: L001 only proofs read it
  match rd:
    case Read.Read{m, _, _, _}:
      m

# what an octet left, as the loop takes it
def turned(
  -words: Array<U32>,
  +left: Nat,
  +at: U32,
  +utf: Utf8.Utf,
  rd: Read.Read
) -> {Walk.turn(Octets.Here{words, left, at, utf, rd})
  == Walk.Turn{words, at, utf, rd, Walk.going(utf, mode(rd))}
  : Walk.Turn}:
  match rd:
    case Read.Read{_, _, _, _}:
      {==}

# the claim of the loop from a place, with the text's state there
def Loop(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +utf: Utf8.Utf,
  +s: Str.St
) -> Type:
  Texted(tree, top, more, overu(Str.real(top, more, s), utf, R.view(tree, left, at)),
    Walk.slow.go(left, Walk.Turn{Held.held(tree), at, utf, Str.fresh(s), Walk.going(utf, mode(Str.fresh(s)))}))

# a text that is over, or refused, when the loop stops
def stopped(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  st: Str.St,
  out: {Walk.inside(mode(Str.fresh(st))) == False{} : Bool}
) -> Texted(tree, top, more, overu(Str.real(top, more, st), Utf8.Whole{}, R.view(tree, left, at)),
  Walk.slow.said(Read.finish(Str.fresh(st)), Held.held(tree), left, at)):
  match st:
    case Str.In{Str.IStr{}, _}:
      Empty.absurd(Texted(tree, top, more, overu(Str.real(top, more, st), Utf8.Whole{}, R.view(tree, left, at)),
        Walk.slow.said(Read.finish(Str.fresh(st)), Held.held(tree), left, at)),
        Bools.impossible(Equal.sym(Bool, True{}, False{}, out)))
    case Str.In{Str.IEsc{}, _}:
      Empty.absurd(Texted(tree, top, more, overu(Str.real(top, more, st), Utf8.Whole{}, R.view(tree, left, at)),
        Walk.slow.said(Read.finish(Str.fresh(st)), Held.held(tree), left, at)),
        Bools.impossible(Equal.sym(Bool, True{}, False{}, out)))
    case Str.In{Str.IUni{_, _}, _}:
      Empty.absurd(Texted(tree, top, more, overu(Str.real(top, more, st), Utf8.Whole{}, R.view(tree, left, at)),
        Walk.slow.said(Read.finish(Str.fresh(st)), Held.held(tree), left, at)),
        Bools.impossible(Equal.sym(Bool, True{}, False{}, out)))
    case Str.In{Str.IHi{_}, _}:
      Empty.absurd(Texted(tree, top, more, overu(Str.real(top, more, st), Utf8.Whole{}, R.view(tree, left, at)),
        Walk.slow.said(Read.finish(Str.fresh(st)), Held.held(tree), left, at)),
        Bools.impossible(Equal.sym(Bool, True{}, False{}, out)))
    case Str.In{Str.IHiEsc{_}, _}:
      Empty.absurd(Texted(tree, top, more, overu(Str.real(top, more, st), Utf8.Whole{}, R.view(tree, left, at)),
        Walk.slow.said(Read.finish(Str.fresh(st)), Held.held(tree), left, at)),
        Bools.impossible(Equal.sym(Bool, True{}, False{}, out)))
    case Str.In{Str.ILo{_, _, _}, _}:
      Empty.absurd(Texted(tree, top, more, overu(Str.real(top, more, st), Utf8.Whole{}, R.view(tree, left, at)),
        Walk.slow.said(Read.finish(Str.fresh(st)), Held.held(tree), left, at)),
        Bools.impossible(Equal.sym(Bool, True{}, False{}, out)))
    case Str.Spoilt{}:
      ({==}, Unit{})
    case Str.Said{_}:
      ({==}, {==})

# one more octet, given what it does to both readers and the loop's claim after
def fed(  # noqa: L001,S009,S010 only proofs read it
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +utf: Utf8.Utf,
  +st: Str.St,
  step: Utf8.Step,
  eqn: {Utf8.step(utf, Held.octet(tree, at)) == step : Utf8.Step},
  stepped: Str.Stepped(top, more, st, step),
  ih: @tr: Str.St -> @u: Utf8.Utf -> @between: Str.Between(Str.done(tr), u) ->  # noqa: S003
    Loop(tree, top, more, left, U32.add(at, 1), u, tr)
) -> Texted(tree, top, more, overu(Str.real(top, more, st), utf, R.view(tree, 1n+left, at)),
  Walk.slow.go(left, Walk.turn(Octets.one.fed(step, Held.held(tree), left, U32.add(at, 1),
    Str.fresh(st))))):
  match step:
    case Utf8.Step{+chars, +next}:
      (+tr, pair) = stepped
      (alone, rest) = pair
      (open, between) = rest
      +oc = Held.octet(tree, at)
      +after = R.view(tree, left, U32.add(at, 1))
      +same = {Equal.trans(Maybe<&2, V.Json>, overu(Str.real(top, more, st), utf, oc <> after),
        overu(Octets.feed(chars, Str.real(top, more, st)), next, after), overu(Str.real(top, more, tr), next, after),
        Equal.trans(Maybe<&2, V.Json>, overu(Str.real(top, more, st), utf, oc <> after),
          Read.run(chars ++ Utf8.text.go(after, next), Str.real(top, more, st)),
          overu(Octets.feed(chars, Str.real(top, more, st)), next, after),
          Equal.cong(String, Maybe<&2, V.Json>, x => Read.run(x, Str.real(top, more, st)),
            Utf8.text.go(oc <> after, utf), chars ++ Utf8.text.go(after, next),
            Facts.text_step(oc, after, utf, chars, next, eqn)),
          Facts.run_append(chars, Utf8.text.go(after, next), Str.real(top, more, st))),
        Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => overu(rd, next, after),
          Octets.feed(chars, Str.real(top, more, st)), Str.real(top, more, tr), open))
        : {overu(Str.real(top, more, st), utf, oc <> after) == overu(Str.real(top, more, tr), next, after)
          : Maybe<&2, V.Json>}}
      %Equal.sym(Read.Read, Octets.feed(chars, Str.fresh(st)), Str.fresh(tr), alone) :
        Texted(tree, top, more, overu(Str.real(top, more, st), utf, oc <> after),
          Walk.slow.go(left, Walk.turn(Octets.Here{Held.held(tree), left, U32.add(at, 1), next, _})))
      %Equal.sym(Walk.Turn,
          Walk.turn(Octets.Here{Held.held(tree), left, U32.add(at, 1), next, Str.fresh(tr)}),
          Walk.Turn{Held.held(tree), U32.add(at, 1), next, Str.fresh(tr), Walk.going(next, mode(Str.fresh(tr)))},
          turned(Held.held(tree), left, U32.add(at, 1), next, Str.fresh(tr))) :
        Texted(tree, top, more, overu(Str.real(top, more, st), utf, oc <> after), Walk.slow.go(left, _))
      moved(tree, top, more, overu(Str.real(top, more, st), utf, oc <> after),
        overu(Str.real(top, more, tr), next, after),
        Walk.slow.go(left, Walk.Turn{Held.held(tree), U32.add(at, 1), next, Str.fresh(tr),
          Walk.going(next, mode(Str.fresh(tr)))}),
        same, ih(tr, next, between))

# a loop that stops does so between characters and out of the text
def halted(
  utf: Utf8.Utf,
  +m: Lex.Mode,
  e: {False{} == Walk.going(utf, m) : Bool}
) -> {utf == Utf8.Whole{} : Utf8.Utf} & {Walk.inside(m) == False{} : Bool}:
  match utf:
    case Utf8.Whole{}:
      ({==}, Equal.sym(Bool, False{}, Walk.inside(m), e))
    case Utf8.Part{cp, left, lo, hi}:
      Empty.absurd({Utf8.Part{cp, left, lo, hi} == Utf8.Whole{} : Utf8.Utf} & {Walk.inside(m) == False{} : Bool},
        Bools.impossible(e))

# a loop that goes on has a text that isn't over
def unsaid(
  s: Str.St,
  +utf: Utf8.Utf,
  between: Str.Between(Str.done(s), utf),
  e: {True{} == Walk.going(utf, mode(Str.fresh(s))) : Bool}
) -> {Str.done(s) == False{} : Bool}:
  match s:
    case Str.In{_, _}:
      {==}
    case Str.Spoilt{}:
      {==}
    case Str.Said{txt}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(Equal.sym(Bool, True{}, False{},
        %between : {True{} == Walk.going(_, Lex.Idle{}) : Bool}
        e)))

# the same, from why it stopped
def stopped.at(
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +utf: Utf8.Utf,
  +s: Str.St,
  why: {utf == Utf8.Whole{} : Utf8.Utf} & {Walk.inside(mode(Str.fresh(s))) == False{} : Bool}
) -> Texted(tree, top, more, overu(Str.real(top, more, s), utf, R.view(tree, left, at)),
  Walk.slow.said(Read.finish(Str.fresh(s)), Held.held(tree), left, at)):
  (whole, out) = why
  %Equal.sym(Utf8.Utf, utf, Utf8.Whole{}, whole) :
    Texted(tree, top, more, overu(Str.real(top, more, s), _, R.view(tree, left, at)),
      Walk.slow.said(Read.finish(Str.fresh(s)), Held.held(tree), left, at))
  stopped(tree, top, more, left, at, s, out)

# the loop from a place, by induction on what is left
def loop(  # noqa: L001,S009 only proofs read it
  left: Nat,
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +at: U32,
  +utf: Utf8.Utf,
  +s: Str.St,
  between: Str.Between(Str.done(s), utf),
  on: Bool,
  e: {on == Walk.going(utf, mode(Str.fresh(s))) : Bool}
) -> Texted(tree, top, more, overu(Str.real(top, more, s), utf, R.view(tree, left, at)),
  Walk.slow.go(left, Walk.Turn{Held.held(tree), at, utf, Str.fresh(s), on})):
  match left on:
    case _ False{}:
      stopped.at(tree, top, more, left, at, utf, s, halted(utf, mode(Str.fresh(s)), e))
    case 0n True{}:
      ({==}, Unit{})
    case 1n+(+n) True{}:
      +o = Held.octet(tree, at)
      %Held.peek_same(tree, at) :
        Texted(tree, top, more, overu(Str.real(top, more, s), utf, R.view(tree, 1n+n, at)),
          Walk.slow.go(n, Walk.turn(Octets.one(_, n, at, utf, Str.fresh(s)))))
      fed(tree, top, more, n, at, utf, s, Utf8.step(utf, o), {==},
        Str.octet(top, more, s, utf, o, unsaid(s, utf, between, e)),
        +t => +u => b => loop(n, tree, top, more, U32.add(at, 1), u, t, b, Walk.going(u, mode(Str.fresh(t))), {==}))

# --- the plain run ---

# characters put on a buffer come off it as they were
def said_back(
  txt: String,
  +buf: List<&2, Char>,
  +out: String
) -> {Lex.text.go(Octets.onto(txt, buf), out) == Lex.text.go(buf, String.append(txt, out)) : String}:
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, txt}:
      said_back(txt, ch <> buf, out)

# nothing after a text is nothing
def none_after(txt: String) -> {String.append(txt, "") == txt : String}:
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, +txt}:
      Equal.cong(String, String, s => SCon{ch, s}, String.append(txt, ""), txt, none_after(txt))

# the text of a buffer that was given a text alone
def said_alone(+txt: String) -> {Lex.text(Octets.onto(txt, [])) == txt : String}:
  Equal.trans(String, Lex.text(Octets.onto(txt, [])), String.append(txt, ""), txt, said_back(txt, [], ""),
    none_after(txt))

# the reader inside a text takes plain octets as its characters
def plain_run(
  +octets: List<&2, U32>,
  plain: Facts.Plain(octets),
  +rest: List<&2, U32>,
  +buf: List<&2, Char>,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>
) -> {R.over(Read.Read{Lex.Str{}, buf, top, more}, List.append(&2, U32, octets, rest)) ==
  R.over(Read.Read{Lex.Str{}, Octets.onto(Utf8.text(octets), buf), top, more}, rest) : Maybe<&2,
    V.Json>}:
  match octets:
    case Nil{}:
      {==}
    case Con{+o, +others}:
      (quote, p1) = plain
      (back, p2) = p1
      (ctrl, p3) = p2
      (+ascii, plain) = p3
      +next = List.append(&2, U32, others, rest)
      %Equal.sym(Maybe<&2, V.Json>, R.over(Read.Read{Lex.Str{}, buf, top, more}, o <> next),
          R.over(Read.feed(Chr{o}, Read.Read{Lex.Str{}, buf, top, more}), next),
          R.over_ascii(Read.Read{Lex.Str{}, buf, top, more}, o, next, ascii)) :
        {_ == R.over(Read.Read{Lex.Str{}, Octets.onto(Utf8.text(o <> others), buf), top, more}, rest)
          : Maybe<&2, V.Json>}
      %Equal.sym(Bool, U32.is_eq(o, 34), False{}, quote) :
        {R.over(Read.in_str(_, U32.is_eq(o, 92), U32.is_lt(o, 32), Chr{o}, buf, top, more), next) ==
          R.over(Read.Read{Lex.Str{}, Octets.onto(Utf8.text(o <> others), buf), top, more}, rest)
          : Maybe<&2, V.Json>}
      %Equal.sym(Bool, U32.is_eq(o, 92), False{}, back) :
        {R.over(Read.in_str(False{}, _, U32.is_lt(o, 32), Chr{o}, buf, top, more), next) ==
          R.over(Read.Read{Lex.Str{}, Octets.onto(Utf8.text(o <> others), buf), top, more}, rest)
          : Maybe<&2, V.Json>}
      %Equal.sym(Bool, U32.is_lt(o, 32), False{}, ctrl) :
        {R.over(Read.in_str(False{}, False{}, _, Chr{o}, buf, top, more), next) ==
          R.over(Read.Read{Lex.Str{}, Octets.onto(Utf8.text(o <> others), buf), top, more}, rest)
          : Maybe<&2, V.Json>}
      %Equal.sym(String, Utf8.text(o <> others), SCon{Chr{o}, Utf8.text(others)},
          Facts.text_ascii(o, others, Equal.sym(Bool, U32.is_lt(o, 128), True{}, ascii))) :
        {R.over(Read.Read{Lex.Str{}, Chr{o} <> buf, top, more}, next) ==
          R.over(Read.Read{Lex.Str{}, Octets.onto(_, buf), top, more}, rest) : Maybe<&2, V.Json>}
      plain_run(others, plain, rest, Chr{o} <> buf, top, more)

# --- a text, after its quote ---

# the reader inside a text that starts here
def opened(+top: Read.Top, +more: List<&2, Parse.Frame>) -> Read.Read:  # noqa: L001 only proofs read it
  Read.Read{Lex.Str{}, [], top, more}

# the run ended at a quote: the text is the run's
def quoted(
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +run: List<&2, U32>,
  plain: Facts.Plain(run),
  +l: Nat,
  +stop: U32,
  +o: U32,
  quote: {True{} == U32.is_eq(o, 34) : Bool}
) -> {R.over(opened(top, more), List.append(&2, U32, run, o <> R.view(tree, l, U32.add(stop, 1)))) ==
  R.over(Read.put.str(Utf8.text(run), top, more), R.view(tree, l, U32.add(stop, 1))) : Maybe<&2,
    V.Json>}:
  +after = R.view(tree, l, U32.add(stop, 1))
  +txt = Utf8.text(run)
  +buf = Octets.onto(txt, [])
  +hit = {Equal.sym(Bool, True{}, U32.is_eq(o, 34), quote) : {U32.is_eq(o, 34) == True{} : Bool}}
  +fed = {%Equal.sym(Bool, U32.is_eq(o, 34), True{}, hit) :
      {Read.in_str(_, U32.is_eq(o, 92), U32.is_lt(o, 32), Chr{o}, buf, top, more) == Read.put.str(txt, top, more)
        : Read.Read}
    %said_alone(txt) : {Read.put.str(Lex.text(buf), top, more) == Read.put.str(_, top, more) : Read.Read}
    {==} : {Read.feed(Chr{o}, Read.Read{Lex.Str{}, buf, top, more}) == Read.put.str(txt, top, more) : Read.Read}}
  Equal.trans(Maybe<&2, V.Json>, R.over(opened(top, more), List.append(&2, U32, run, o <> after)),
    R.over(Read.Read{Lex.Str{}, buf, top, more}, o <> after), R.over(Read.put.str(txt, top, more), after),
    plain_run(run, plain, o <> after, [], top, more),
    Equal.trans(Maybe<&2, V.Json>, R.over(Read.Read{Lex.Str{}, buf, top, more}, o <> after),
      R.over(Read.feed(Chr{o}, Read.Read{Lex.Str{}, buf, top, more}), after),
      R.over(Read.put.str(txt, top, more), after),
      R.over_ascii(Read.Read{Lex.Str{}, buf, top, more}, o, after, R.eq_low(o, 34, hit, {==})),
      Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, after),
        Read.feed(Chr{o}, Read.Read{Lex.Str{}, buf, top, more}), Read.put.str(txt, top, more), fed)))

# past the run: the quote ends the text, else the reading goes on from there
def ended(  # noqa: L001,S009 only proofs read it
  quote: Bool,
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +run: List<&2, U32>,
  plain: Facts.Plain(run),
  +count: Nat,
  +lt: Nat,
  +stop: U32,
  e: {quote == U32.is_eq(Held.octet(tree, stop), 34) : Bool},
  copied: {Octets.copy(count, Held.held(tree), stop)  # noqa: S003
    == (Held.held(tree), Utf8.text(run)) : Array<U32> & String}
) -> Texted(tree, top, more, R.over(opened(top, more),
  List.append(&2, U32, run, R.view(tree, 1n+lt, stop))),
  Walk.text.at(quote, count, Held.held(tree), lt, stop)):
  match quote:
    case True{}:
      +o = Held.octet(tree, stop)
      %Equal.sym(Array<U32> & String, Octets.copy(count, Held.held(tree), stop), (Held.held(tree), Utf8.text(run)),
        copied) :
        Texted(tree, top, more, R.over(opened(top, more), List.append(&2, U32, run, R.view(tree, 1n+lt, stop))),
          Walk.text.copy(_, lt, U32.add(stop, 1)))
      ({==}, quoted(tree, top, more, run, plain, lt, stop, o, e))
    case False{}:
      +buf = Octets.onto(Utf8.text(run), [])
      %Equal.sym(Array<U32> & String, Octets.copy(count, Held.held(tree), stop), (Held.held(tree), Utf8.text(run)),
        copied) :
        Texted(tree, top, more, R.over(opened(top, more), List.append(&2, U32, run, R.view(tree, 1n+lt, stop))),
          Walk.slow(_, 1n+lt, stop))
      moved(tree, top, more, R.over(opened(top, more), List.append(&2, U32, run, R.view(tree, 1n+lt, stop))),
        overu(Str.real(top, more, Str.In{Str.IStr{}, buf}), Utf8.Whole{}, R.view(tree, 1n+lt, stop)),
        Walk.slow.go(1n+lt, Walk.Turn{Held.held(tree), stop, Utf8.Whole{}, Str.fresh(Str.In{Str.IStr{}, buf}),
          True{}}),
        plain_run(run, plain, R.view(tree, 1n+lt, stop), [], top, more),
        loop(1n+lt, tree, top, more, stop, Utf8.Whole{}, Str.In{Str.IStr{}, buf}, Unit{}, True{}, {==}))

# a run that the words ran out on reads nothing
def ran_out(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +before: Maybe<&2, V.Json>,
  -words: Array<U32>,
  +at: U32,
  same: {words == Held.held(tree) : Array<U32>}
) -> Texted(tree, top, more, before, Walk.Out{Walk.Cur{words, 0n, at}, None{}}):
  (Equal.sym(Array<U32>, Held.held(tree), words, Equal.sym(Array<U32>, words, Held.held(tree), same)), Unit{})

# a run that stopped at an octet, from its account in the lemmas' own octets
def stopped_at(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +count: Nat,
  +lt: Nat,
  +stop: U32,
  +there: U32,
  split: {R.view(tree, left, at) == List.append(&2, U32, R.view(tree, count, at),  # noqa: S003
    R.view(tree, 1n+lt, stop)) : List<&2,



    U32>},
  plain: Facts.Plain(R.view(tree, count, at)),
  copied: {Octets.copy(count, Held.held(tree), stop) == (Held.held(tree),
    Utf8.text(R.view(tree, count, at))) : Array<U32> & String},
  here: {there == Held.octet(tree, stop) : U32}
) -> Texted(tree, top, more, R.over(opened(top, more), R.view(tree, left, at)),
  Walk.text.at(U32.is_eq(there, 34), count, Held.held(tree), lt, stop)):
  %Equal.sym(U32, there, Held.octet(tree, stop), here) :
    Texted(tree, top, more, R.over(opened(top, more), R.view(tree, left, at)),
      Walk.text.at(U32.is_eq(_, 34), count, Held.held(tree), lt, stop))
  %Equal.sym(List<&2, U32>, R.view(tree, left, at),
      List.append(&2, U32, R.view(tree, count, at), R.view(tree, 1n+lt, stop)), split) :
    Texted(tree, top, more, R.over(opened(top, more), _),
      Walk.text.at(U32.is_eq(Held.octet(tree, stop), 34), count, Held.held(tree), lt, stop))
  ended(U32.is_eq(Held.octet(tree, stop), 34), tree, top, more, R.view(tree, count, at), plain, count, lt, stop,
    {==}, copied)

# the octets as ezjson's facts give them are the ones the lemmas read
def same_view(
  +tree: Held.Tree,
  +count: Nat,
  +at: U32
) -> {Octets.octets.go(count, Octets.peek(Held.held(tree), at), at)
  == R.view(tree, count, at) : List<&2, U32>}:
  %Held.peek_same(tree, at) : {Octets.octets.go(count, _, at) == R.view(tree, count, at) : List<&2, U32>}
  Equal.sym(List<&2, U32>, R.view(tree, count, at),
    Octets.octets.go(count, (Held.held(tree), Held.octet(tree, at)), at), Held.octets_same.go(tree, count, at))

# the run's split, in the lemmas' octets
def split_view(
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +count: Nat,
  +rest: Nat,
  +stop: U32,
  split: {Octets.octets.go(left, Octets.peek(Held.held(tree), at), at)  # noqa: S003
    == List.append(&2, U32, Octets.octets.go(count, Octets.peek(Held.held(tree), at), at),
    Octets.octets.go(rest, Octets.peek(Held.held(tree), stop), stop)) : List<&2, U32>}
) -> {R.view(tree, left, at) == List.append(&2, U32, R.view(tree, count, at),
  R.view(tree, rest, stop))
    : List<&2, U32>}:
  %same_view(tree, left, at) : {_ == List.append(&2, U32, R.view(tree, count, at), R.view(tree, rest, stop))
    : List<&2, U32>}
  %same_view(tree, count, at) : {Octets.octets.go(left, Octets.peek(Held.held(tree), at), at) ==
    List.append(&2, U32, _, R.view(tree, rest, stop)) : List<&2, U32>}
  %same_view(tree, rest, stop) : {Octets.octets.go(left, Octets.peek(Held.held(tree), at), at) ==
    List.append(&2, U32, Octets.octets.go(count, Octets.peek(Held.held(tree), at), at), _) : List<&2, U32>}
  split

# the run's copy, in the lemmas' octets
def copied_view(
  +tree: Held.Tree,
  +count: Nat,
  +at: U32,
  +stop: U32,
  copied: {Octets.copy(count, Held.held(tree), stop) ==(Held.held(tree),  # noqa: S003
    Utf8.text(Octets.octets.go(count, Octets.peek(Held.held(tree), at), at))) : Array<U32> & String}
) -> {Octets.copy(count, Held.held(tree), stop) == (Held.held(tree),
  Utf8.text(R.view(tree, count, at)))
    : Array<U32> & String}:
  %same_view(tree, count, at) : {Octets.copy(count, Held.held(tree), stop) == (Held.held(tree), Utf8.text(_))
    : Array<U32> & String}
  copied

# what a run's end says, by the octets left
def ran_rest(  # noqa: L001,S009 only proofs read it
  rest: Nat,
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  +count: Nat,
  +stop: U32,
  +there: U32,
  split: {R.view(tree, left, at) == List.append(&2, U32, R.view(tree, count, at),  # noqa: S003
    R.view(tree, rest, stop)) : List<&2,



    U32>},
  plain: Facts.Plain(R.view(tree, count, at)),
  copied: {Octets.copy(count, Held.held(tree), stop) == (Held.held(tree),
    Utf8.text(R.view(tree, count, at))) : Array<U32> & String},
  stops: Facts.Stop(rest, Held.held(tree), stop, there)
) -> Texted(tree, top, more, R.over(opened(top, more), R.view(tree, left, at)),
  Walk.text.ran(Octets.Ran{Held.held(tree), rest, stop, count, there})):
  match rest:
    case 0n:
      ran_out(tree, top, more, R.over(opened(top, more), R.view(tree, left, at)), Held.held(tree), stop, {==})
    case 1n+(+l):
      stopped_at(tree, top, more, left, at, count, l, stop, there, split, plain, copied, stops)

# a run of plain octets, from what ezjson says of it
def passed_run(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +left: Nat,
  +at: U32,
  ran: Octets.Ran,
  facts: Facts.Passed(Held.held(tree), left, at, ran)
) -> Texted(tree, top, more, R.over(opened(top, more), R.view(tree, left, at)), Walk.text.ran(ran)):
  match ran:
    case Octets.Ran{words, +rest, +stop, +count, +there}:
      (same, p1) = facts
      (total, p2) = p1
      (split, p3) = p2
      (plain, p4) = p3
      (copied, stops) = p4
      %same : Texted(tree, top, more, R.over(opened(top, more), R.view(tree, left, at)),
        Walk.text.ran(Octets.Ran{_, rest, stop, count, there}))
      ran_rest(rest, tree, top, more, left, at, count, stop, there,
        split_view(tree, left, at, count, rest, stop, split),
        %same_view(tree, count, at) : Facts.Plain(_)
        plain,
        copied_view(tree, count, at, stop, copied),
        stops)

# the text that starts here, after its quote
def text_of(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>
) -> Texted(tree, top, more, R.over(opened(top, more), R.view(tree, left, at)),
    Walk.text.of(Walk.Cur{Held.held(tree), left, at})):
  passed_run(tree, top, more, left, at,
    Octets.run.str(left, Octets.mark.str(Octets.peek(Held.held(tree), at)), at, 0n),
    Facts.run_plain(left, Held.held(tree), at))

# the text after a quote that was looked for
def text_open(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +opens: {R.passed(7, top, more) == opened(top, more) : Read.Read},
  past: Walk.Past,
  tokened: R.Tokened(tree, left, at, top, more, 7, past)
) -> Texted(tree, top, more, R.over(Read.idle(top, more), R.view(tree, left, at)),
  Walk.text.open(past)):
  match past:
    case Walk.Past{Walk.Cur{words, +l, +a}, True{}}:
      (+same, +eq) = tokened
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Texted(tree, top, more, R.over(Read.idle(top, more), R.view(tree, left, at)),
          Walk.text.of(Walk.Cur{_, l, a}))
      moved(tree, top, more, R.over(Read.idle(top, more), R.view(tree, left, at)),
        R.over(opened(top, more), R.view(tree, l, a)), Walk.text.of(Walk.Cur{Held.held(tree), l, a}),
        Equal.trans(Maybe<&2, V.Json>, R.over(Read.idle(top, more), R.view(tree, left, at)),
          R.over(R.passed(7, top, more), R.view(tree, l, a)), R.over(opened(top, more), R.view(tree, l, a)), eq,
          Equal.cong(Read.Read, Maybe<&2, V.Json>, rd => R.over(rd, R.view(tree, l, a)), R.passed(7, top, more),
            opened(top, more), opens)),
        text_of(tree, l, a, top, more))
    case Walk.Past{Walk.Cur{words, +l, +a}, False{}}:
      (same, eq) = tokened
      (same, Unit{})

# a text that stands here, where a quote opens one
def text(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +left: Nat,
  +at: U32,
  +top: Read.Top,
  +more: List<&2, Parse.Frame>,
  +opens: {R.passed(7, top, more) == opened(top, more) : Read.Read}
) -> Texted(tree, top, more, R.over(Read.idle(top, more), R.view(tree, left, at)),
  Walk.text(Walk.Cur{Held.held(tree), left, at})):
  text_open(tree, left, at, top, more, opens, Walk.token(Walk.Cur{Held.held(tree), left, at}, 7),
    R.token_ok(tree, left, at, top, more, 7, {==}))
