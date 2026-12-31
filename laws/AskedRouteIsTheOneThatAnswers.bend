# What a program or a plugin is told when it asks which route a request is for,
# without serving it: the id of the route that would answer
# (laws/FirstRouteAnswers.bend, under the same words: the first one listed that
# has the path and the method, HEAD as GET), so that what is said of an id is
# said of the requests that reach its handler. It is none where no route
# answers, and "" for a route whose id another route has too: what is said of
# one of them is not then taken to be said of the other. A route in a group is
# asked about as one that stands where the group does.
import Base
import ezhttp@0.61.0.0/src/qs.bend as Qs
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/shape.bend as S
import ./defs/Finding.bend as Defs
import ../main.bend as T
import ../src/input.bend as I
import ../src/document.bend as D
import ../src/declared.bend as Declared
import ../src/route.bend as R

# LAW: the route with this path and method is the one named when none before it
# has both, whatever is after it: the hypotheses, and so the route, are those of
# the answering one (FirstRouteAnswers' first_found)
law first_chosen:
  for before: List<&1, R.Route<R.Sound{}>>
  for +verb: String
  for +path: String
  for +id: String
  for says: String
  for inputs: List<&2, I.Input>
  for status: U32
  for answer: S.Shape
  for refused: List<&2, Declared.Refusal()>
  for sends: List<&2, Declared.Sent()>
  for tag: String
  for run: R.Asked -> IO(R.Said)
  for after: List<&1, R.Route<R.Sound{}>>
  for -rest: List<&2, D.Doc>
  for +parts: List<&2, String>
  for +pairs: List<&2, Qs.Kv()>
  for +none: {Defs.any_answers(before, verb, parts) == False{} : Bool}
  for +has: {R.slots(String.split(path, '/'), parts) == Some{pairs}
    : Maybe<&2, List<&2, Qs.Kv()>>}
  for +same: {String.eq(verb, verb) == True{} : Bool}
  {R.chosen(R.told(List.append(&1, R.Route<R.Sound{}>, before,
    R.made(R.Sound{}, D.Doc{verb, path, id, says, inputs, status, answer, refused, sends,
      tag}, run) <> after), rest), verb, parts) == Some{id}
    : Maybe<&2, String>}

# LAW: routes of which none has both are passed over, those of their groups
# too: of routes alone, none is named
law none_chosen:
  for routes: List<&1, R.Route<R.Sound{}>>
  for -rest: List<&2, D.Doc>
  for +verb: String
  for +parts: List<&2, String>
  for +none: {Defs.any_answers(routes, verb, parts) == False{} : Bool}
  {R.chosen(R.told(routes, rest), verb, parts) == R.chosen(rest, verb, parts)
    : Maybe<&2, String>}

# LAW: the routes of a group are looked among where the group stands, before
# those after it, as `find` looks (FirstRouteAnswers). With the two laws above,
# the route named is the one found, however deep its group
law group_opened:
  for tag: String
  for inner: List<&1, R.Route<R.Sound{}>>
  for after: List<&1, R.Route<R.Sound{}>>
  for rest: List<&2, D.Doc>
  {R.told(R.Group{tag, inner} <> after, rest)
    == R.told(inner, R.told(after, rest)) : List<&2, D.Doc>}

# LAW: a request for the document is for no route
law document_unasked:
  for docs: List<&2, D.Doc>
  for method: String
  for +target: String
  for +document: {String.eq(Qs.target.path(target), "/openapi.json") == True{}
    : Bool}
  {R.asked(docs, method, target) == None{} : Maybe<&2, String>}

# LAW: any other is looked for as it is when it is answered (FirstRouteAnswers'
# found_answers): by the same method, path and parts
law route_asked:
  for +docs: List<&2, D.Doc>
  for +method: String
  for +target: String
  for +other: {String.eq(Qs.target.path(target), "/openapi.json") == False{}
    : Bool}
  {R.asked(docs, method, target)
    == R.own(docs, R.chosen(docs, R.verb(method),
      R.parts(String.split(Qs.target.path(target), '/'))))
    : Maybe<&2, String>}

# LAW: where no route was chosen, no name is given
law none_named:
  for docs: List<&2, D.Doc>
  {R.own(docs, None{}) == None{} : Maybe<&2, String>}

# LAW: a route's id is given when no two routes have it
law own_id:
  for +docs: List<&2, D.Doc>
  for +id: String
  for +alone: {R.shared(id, docs) == False{} : Bool}
  {R.own(docs, Some{id}) == Some{id} : Maybe<&2, String>}

# LAW: and "" when two do
law shared_blank:
  for +docs: List<&2, D.Doc>
  for +id: String
  for +twice: {R.shared(id, docs) == True{} : Bool}
  {R.own(docs, Some{id}) == Some{""} : Maybe<&2, String>}

# LAW: two routes that have an id share it, wherever in the list they are
law two_share:
  for +before: List<&2, D.Doc>
  for +one: D.Doc
  for +between: List<&2, D.Doc>
  for +two: D.Doc
  for +after: List<&2, D.Doc>
  for +id: String
  for +first: {R.named(id, [one]) == True{} : Bool}
  for +second: {R.named(id, [two]) == True{} : Bool}
  {R.shared(id, List.append(&2, D.Doc, before,
    one <> List.append(&2, D.Doc, between, two <> after))) == True{} : Bool}

# LAW: an id that no other route has is not shared
law one_alone:
  for +before: List<&2, D.Doc>
  for +one: D.Doc
  for +after: List<&2, D.Doc>
  for +id: String
  for +unnamed: {R.named(id, before) == False{} : Bool}
  for +unfollowed: {R.named(id, after) == False{} : Bool}
  for +clear: {R.shared(id, after) == False{} : Bool}
  {R.shared(id, List.append(&2, D.Doc, before, one <> after)) == False{} : Bool}

# LAW: what the program is given says this of every request, in their order
law each_asked:
  for +docs: List<&2, D.Doc>
  for method: String
  for target: String
  for more: List<&2, R.Line()>
  {R.asked.each(docs, (method, target) <> more)
    == R.asked(docs, method, target) <> R.asked.each(docs, more)
    : List<&2, Maybe<&2, String>>}

# LAW: and it is of these routes
law of_the_routes:
  for routes: List<&1, R.Route<R.Sound{}>>
  for requests: List<&2, R.Line()>
  {T.asked(routes)(requests)
    == R.asked.each(R.told(routes, []), requests)
    : List<&2, Maybe<&2, String>>}
