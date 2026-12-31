# A route says which headers its answers have,
# `T.sends([(201, "Location", "Where the note is.")], route)`, and the document
# then has, under the answer of that status, each of them as a text with what is
# said of it (that the operation's answers are these is in
# DocumentTellsTheAnswers). A status with no other answer gets one, so it can be
# written before or after the `T.refuses` of that status. Nothing of what the
# server answers changes. Each status is 200 to 599, each name one that a
# handler may set (HandlersHeadersAreSent), and none is declared twice under one
# status, in any letters: for any other list the route `sends` gives has a type
# that says HeadersDeclaredWrong, with the reason, which the compiler shows.
#
# Not promised: that a handler sets the headers declared, or only those.
# Declaring is telling, not checking what the handler does.
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/shape.bend as S
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/check.bend as Check
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/number.bend as N
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/object.bend as Object
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/declared.bend as Shapes
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/defs/objects.bend as Members
import ./defs/Headers.bend as Defs
import ../main.bend as T
import ../src/input.bend as I
import ../src/document.bend as D
import ../src/route.bend as R
import ../src/declared.bend as Declared

# LAW: a declaration is taken exactly when it is right
law right_taken:
  for +sends: List<&2, Defs.Sent()>
  {Defs.fine(Declared.missent(sends)) == Defs.declared(sends, []) : Bool}

# LAW: a route has its headers after those it had, and is the same in all else,
# what it runs included
law headers_kept:
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  for +verb: String
  for +path: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for +refused: List<&2, Declared.Refusal()>
  for +had: List<&2, Declared.Sent()>
  for run: R.Asked -> IO(R.Said)
  {T.sends(sends, R.made(R.Sound{}, D.Doc{verb, path, id, says, inputs,
      status, answer, refused, had, tag}, run))
    == R.made(T.Declaring(sends, R.made(R.Sound{}, D.Doc{verb, path, id, says,
        inputs, status, answer, refused, had, tag}, run)),
      D.Doc{verb, path, id, says, inputs, status, answer, refused,
        List.append(&2, Declared.Sent(), had, sends), tag}, run)
    : R.Route<T.Declaring(sends, R.made(R.Sound{}, D.Doc{verb, path, id, says,
      inputs, status, answer, refused, had, tag}, run))>}

# LAW: the type of a route with its headers says whether they are declared
# right, and if not, why
law headers_type:
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  for +verb: String
  for +path: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for +refused: List<&2, Declared.Refusal()>
  for +had: List<&2, Declared.Sent()>
  for run: R.Asked -> IO(R.Said)
  {T.Declaring(sends, R.made(R.Sound{}, D.Doc{verb, path, id, says, inputs, status,
      answer, refused, had, tag}, run))
    == T.sending(Declared.missent(List.append(&2, Declared.Sent(), had, sends)))
    : R.Declaration}

# LAW: the headers under a status are those declared under it
law under_status:
  for +sends: List<&2, Defs.Sent()>
  for +code: String
  {D.fields(sends, code) == Defs.under(sends, code)
    : List<&2, Object.Member()>}

# LAW: an answer that has some gets them as its `headers`
law answer_gets:
  for +says: String
  for +code: String
  for +shape: S.Shape
  for +name: String
  for +value: Value.Json
  for +more: List<&2, Object.Member()>
  {Check.member(D.noting((name, value) <> more,
      Defs.answer(D.answered(code, says, shape))), "headers")
    == Some{Object.object((name, value) <> more)} : Maybe<&2, Value.Json>}

# LAW: every status a header is declared under has an answer
law status_answered:
  for +before: List<&2, Declared.Sent()>
  for +status: U32
  for +name: String
  for +says: String
  for +after: List<&2, Declared.Sent()>
  for +answers: List<&2, Object.Member()>
  {Shapes.has(N.digits(status), Members.keys(D.noted(
      List.append(&2, Declared.Sent(), before, (status, (name, says)) <> after),
      answers))) == True{} : Bool}
