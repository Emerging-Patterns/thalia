# The proofs of laws/DocumentTellsTheHeaders.bend.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/number.bend as N
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/object.bend as Object
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/declared.bend as Shapes
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/facts/text.bend as Text
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/facts/defs/objects.bend as Members
import ../laws/defs/Headers.bend as Defs
import ../laws/defs/Refusals.bend as Refusals
import ../laws/DocumentTellsTheHeaders.bend as Laws
import ./HandlersHeadersAreSent.bend as Sent
import ../main.bend as T
import ../src/document.bend as D
import ../src/route.bend as R
import ../src/declared.bend as Declared
import ../src/headers.bend as Headers

# a text is among others exactly when they have it
law among:
  for +one: String
  for +texts: List<&2, String>
  {Shapes.has(one, texts) == Defs.among(one, texts) : Bool}

# by the texts
def among(one, texts):
  match texts:
    case Nil{}:
      {==}
    case Con{+text, +more}:
      Equal.cong(Bool, Bool, rest => Bool.or(String.eq(one, text), rest),
        Shapes.has(one, more), Defs.among(one, more), among(one, more))

# the reason for one declaration, then the rest
law step:
  for +is_one: Bool
  for +named: Bool
  for +new: Bool
  for +name: String
  for rest: Unit -> Maybe<&2, String>
  {Defs.fine(Declared.sent.next(Declared.sent.wrong(is_one, named, new, name),
      rest))
    == Bool.and(is_one, Bool.and(named, Bool.and(new,
      Defs.fine(rest(Unit{}))))) : Bool}

# by the three
def step(is_one, named, new, name, rest):
  match is_one named new:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

# what was seen is gone through alike
law right:
  for +sends: List<&2, Defs.Sent()>
  for +seen: List<&2, String>
  {Defs.fine(Declared.missent.go(sends, seen)) == Defs.declared(sends, seen)
    : Bool}

# by the declarations
def right(sends, seen):
  match sends:
    case Nil{}:
      {==}
    case Con{(+code, (+name, +says)), +more}:
      +key = Defs.key(code, name)
      %right(more, key <> seen) :
        {Defs.fine(Declared.missent.go((code, (name, says)) <> more, seen))
          == Bool.and(Defs.status(code), Bool.and(Defs.may(name, ""),
            Bool.and(Bool.not(Defs.among(key, seen)), _))) : Bool}
      %among(key, seen) :
        {Defs.fine(Declared.missent.go((code, (name, says)) <> more, seen))
          == Bool.and(Defs.status(code), Bool.and(Defs.may(name, ""),
            Bool.and(Bool.not(_),
              Defs.fine(Declared.missent.go(more, key <> seen))))) : Bool}
      %Sent.fine(name, "") :
        {Defs.fine(Declared.missent.go((code, (name, says)) <> more, seen))
          == Bool.and(Defs.status(code), Bool.and(_,
            Bool.and(Bool.not(Shapes.has(key, seen)),
              Defs.fine(Declared.missent.go(more, key <> seen))))) : Bool}
      step(Declared.is_status(code), Headers.fine(name, ""),
        Bool.not(Shapes.has(key, seen)), name,
        _u => Declared.missent.go(more, key <> seen))

def Laws.right_taken(sends):
  right(sends, [])

# a route with no trouble is the one with the headers told
law kept:
  for +trouble: Maybe<&2, String>
  for +sends: List<&2, Declared.Sent()>
  for +doc: D.Doc
  for run: R.Asked -> IO(R.Said)
  for +sound: {trouble == None{} : Maybe<&2, String>}
  {Defs.taken(trouble, T.noting(trouble, sends, doc, run), sound)
    == R.Route{T.heading(doc, sends), run} : R.Route}

# by the trouble
def kept(trouble, sends, doc, run, sound):
  match trouble:
    case None{}:
      {==}
    case Some{why}:
      Empty.absurd({Defs.taken(Some{why}, T.noting(Some{why}, sends, doc, run),
          sound) == R.Route{T.heading(doc, sends), run} : R.Route},
        Refusals.impossible(why, sound))

def Laws.headers_kept(
  sends,
  verb,
  path,
  id,
  says,
  inputs,
  status,
  answer,
  refused,
  had,
  run,
  sound
):
  kept(Declared.missent(List.append(&2, Declared.Sent(), had, sends)), sends,
    D.Doc{verb, path, id, says, inputs, status, answer, refused, had}, run,
    sound)

# one of a status, or not
law one:
  for +here: Bool
  for +name: String
  for +says: String
  for +rest: List<&2, Object.Member()>
  {D.kept(here, (name, Defs.told(says)), rest)
    == Defs.mine(here, name, says, rest) : List<&2, Object.Member()>}

# by whether it is
def one(here, name, says, rest):
  match here:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.under_status(sends, code):
  match sends:
    case Nil{}:
      {==}
    case Con{(+at, (+name, +says)), +more}:
      %Laws.under_status(more, code) :
        {D.fields((at, (name, says)) <> more, code)
          == Defs.mine(String.eq(N.digits(at), code), name, says, _)
          : List<&2, Object.Member()>}
      one(String.eq(N.digits(at), code), name, says, D.fields(more, code))

def Laws.answer_gets(_says, _code, _shape, _name, _value, _more):
  {==}

# a text is had whatever comes before it
law later:
  for +one: String
  for +first: List<&2, Object.Member()>
  for +last: List<&2, Object.Member()>
  for +had: {Shapes.has(one, Members.keys(last)) == True{} : Bool}
  {Shapes.has(one, Members.keys(
    List.append(&2, Object.Member(), first, last))) == True{} : Bool}

# an `or` with what holds
law or_true:
  for +one: Bool
  {Bool.or(one, True{}) == True{} : Bool}

def or_true(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# by what comes before
def later(one, first, last, had):
  match first:
    case Nil{}:
      had
    case Con{(+name, _), +more}:
      %Equal.sym(Bool, Shapes.has(one, Members.keys(
          List.append(&2, Object.Member(), more, last))), True{},
        later(one, more, last, had)) :
        {Bool.or(String.eq(one, name), _) == True{} : Bool}
      or_true(String.eq(one, name))

# a declared status is among those that get an answer of their own
law own:
  for +before: List<&2, Declared.Sent()>
  for +status: U32
  for +name: String
  for +says: String
  for +after: List<&2, Declared.Sent()>
  for +all: List<&2, Declared.Sent()>
  {Shapes.has(N.digits(status), Members.keys(D.unanswered(
    List.append(&2, Declared.Sent(), before, (status, (name, says)) <> after),
    all))) == True{} : Bool}

# by what is declared before
def own(before, status, name, says, after, all):
  match before:
    case Nil{}:
      %Equal.sym(Bool, String.eq(N.digits(status), N.digits(status)), True{},
        Text.text_same(N.digits(status))) :
        {Bool.or(_, Shapes.has(N.digits(status),
          Members.keys(D.unanswered(after, all)))) == True{} : Bool}
      {==}
    case Con{(+at, _), +more}:
      %Equal.sym(Bool, Shapes.has(N.digits(status), Members.keys(D.unanswered(
          List.append(&2, Declared.Sent(), more,
            (status, (name, says)) <> after), all))), True{},
        own(more, status, name, says, after, all)) :
        {Bool.or(String.eq(N.digits(status), N.digits(at)), _) == True{} : Bool}
      or_true(String.eq(N.digits(status), N.digits(at)))

def Laws.status_answered(before, status, name, says, after, answers):
  match before:
    case Nil{}:
      later(N.digits(status),
        D.noted.each(answers, (status, (name, says)) <> after),
        D.unanswered((status, (name, says)) <> after,
          (status, (name, says)) <> after),
        own([], status, name, says, after, (status, (name, says)) <> after))
    case Con{+first, +more}:
      later(N.digits(status),
        D.noted.each(answers, first <> List.append(&2, Declared.Sent(), more,
          (status, (name, says)) <> after)),
        D.unanswered(first <> List.append(&2, Declared.Sent(), more,
            (status, (name, says)) <> after),
          first <> List.append(&2, Declared.Sent(), more,
            (status, (name, says)) <> after)),
        own(first <> more, status, name, says, after,
          first <> List.append(&2, Declared.Sent(), more,
            (status, (name, says)) <> after)))
