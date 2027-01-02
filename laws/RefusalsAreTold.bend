# A route can say what refusals of its own it has, `T.refuses([(404, "No such
# note.")], T.get(..))`, and the document then has, for each, an answer of that
# status with what is said of it and the shape of a refusal, an object with a
# text as its `detail`, by the name HTTPRefusal, which the 415 of a route with a
# body has too. Nothing else of the operation
# changes, and nothing of what the server answers: the route runs the same
# handler under the same method and path. A route that declares none is told of
# as before. Each refusal's status is 400 to 599, is not the status of the
# route's own answer, is declared once, and is not 422 when the route has
# inputs, which the document already answers with the errors' shape. For any
# other list the route `refuses` gives has a type that says
# RefusalsDeclaredWrong, with the reason, which no list of routes takes, and the
# compiler shows it.
#
# Not promised: that a handler refuses with no other status than those
# declared, or with one of them at all. Declaring is telling, not checking what
# the handler does.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x0dcd635e47a96b010e60ca265118e226/src/shape.bend as S
import 0x0dcd635e47a96b010e60ca265118e226/src/check.bend as Check
import 0x0dcd635e47a96b010e60ca265118e226/src/object.bend as Object
import 0x0dcd635e47a96b010e60ca265118e226/src/json_schema.bend as J
import 0x0dcd635e47a96b010e60ca265118e226/src/declared.bend as Shapes
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/defs/objects.bend as Members
import ./defs/Documents.bend as Defs
import ./defs/Refusals.bend as Refusals
import ../main.bend as T
import ../src/input.bend as I
import ../src/document.bend as D
import ../src/route.bend as R
import ../src/declared.bend as Declared

# LAW: a route has its refusals after those it had, and is the same in all else,
# what it runs included
law refusals_kept:
  for +refused: List<&2, Declared.Refusal()>
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  for +verb: String
  for +path: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for +had: List<&2, Declared.Refusal()>
  for run: R.Asked -> IO(R.Said)
  {T.refuses(refused, R.made(R.Sound{}, D.Doc{verb, path, id, says, inputs,
      status, answer, had, sends, tag}, run))
    == R.made(T.Refused(refused, R.made(R.Sound{}, D.Doc{verb, path, id, says,
        inputs, status, answer, had, sends, tag}, run)),
      D.Doc{verb, path, id, says, inputs, status, answer,
        List.append(&2, Declared.Refusal(), had, refused), sends, tag}, run)
    : R.Route<T.Refused(refused, R.made(R.Sound{}, D.Doc{verb, path, id, says,
      inputs, status, answer, had, sends, tag}, run))>}

# LAW: what the document says of a route besides its answers is what it says of
# the one that declares no refusal
law rest_unchanged:
  for +verb: String
  for +path: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for +refused: List<&2, Declared.Refusal()>
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  for +name: String
  for +differ: {String.eq("responses", name) == False{} : Bool}
  {Check.member(D.operation(D.Doc{verb, path, id, says, inputs, status, answer,
      refused, sends, tag}), name)
    == Check.member(D.operation(D.Doc{verb, path, id, says, inputs, status,
      answer, [], [], tag}), name) : Maybe<&2, Value.Json>}

# LAW: the shape of a refusal is an object with a text as its `detail`, and is
# under `components` between those of the route's inputs and of the next routes
law component_told:
  for +verb: String
  for +path: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for +one: Declared.Refusal()
  for +more: List<&2, Declared.Refusal()>
  for +after: List<&2, D.Doc>
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  {D.components(D.Doc{verb, path, id, says, inputs, status, answer,
      one <> more, sends, tag} <> after)
    == List.concat(&2, Object.Member(), [J.named(D.shapes(), answer),
      D.inputs.named(inputs),
      [("HTTPRefusal", Refusals.shape())],
      D.components(after)]) : List<&2, Object.Member()>}

# LAW: in an operation declared right each status is once
law statuses_single:
  for +status: U32
  for +answer: S.Shape
  for +inputs: List<&2, I.Input>
  for +refused: List<&2, Declared.Refusal()>
  for +sound: {Declared.misrefused(refused, status, inputs) == None{}
    : Maybe<&2, String>}
  {Shapes.distinct(Members.keys(List.append(&2, Object.Member(),
    D.own(status, answer, inputs, refused),
    Defs.refusals(refused)))) == True{}
    : Bool}

# LAW: a list declared right has only statuses of errors, none that of the
# route's own answer, and no 422 when the route has inputs
law refusals_right:
  for +status: U32
  for +inputs: List<&2, I.Input>
  for +refused: List<&2, Declared.Refusal()>
  for +code: U32
  for +has: {Declared.among(code, Declared.codes(refused)) == True{} : Bool}
  for +sound: {Declared.misrefused(refused, status, inputs) == None{}
    : Maybe<&2, String>}
  ({Bool.and(U32.is_ge(code, 400), U32.is_lt(code, 600)) == True{} : Bool}
    & {U32.is_eq(code, status) == False{} : Bool}
    & {Bool.or(Declared.unasked(inputs), Bool.not(U32.is_eq(code, 422)))
      == True{} : Bool})

# LAW: a refusal that is all of that is declared right
law right_compiles:
  for +status: U32
  for +inputs: List<&2, I.Input>
  for +code: U32
  for +says: String
  for +ge: {U32.is_ge(code, 400) == True{} : Bool}
  for +lt: {U32.is_lt(code, 600) == True{} : Bool}
  for +other: {U32.is_eq(code, status) == False{} : Bool}
  for +free: {U32.is_eq(code, 422) == False{} : Bool}
  {Declared.misrefused([(code, says)], status, inputs) == None{}
    : Maybe<&2, String>}

# LAW: the type of a route with its refusals says whether the list is declared
# right, and if not, why
law declared_type:
  for +refused: List<&2, Declared.Refusal()>
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  for +verb: String
  for +path: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for +had: List<&2, Declared.Refusal()>
  for run: R.Asked -> IO(R.Said)
  {T.Refused(refused, R.made(R.Sound{}, D.Doc{verb, path, id, says, inputs, status,
      answer, had, sends, tag}, run))
    == T.refusing(Declared.misrefused(List.append(&2, Declared.Refusal(),
      had, refused), status, inputs)) : R.Declaration}
