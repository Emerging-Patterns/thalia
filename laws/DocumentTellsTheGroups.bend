# `T.tagged("Articles", routes)` puts routes in a group: the document gives the
# operation of each the `tags` ["Articles"], by which Scalar and Swagger UI sort
# them. A route in no group has no `tags`, and `""` names no group. Of one group
# inside another the inner name stands, so a group around a joined list names
# the routes that have none. A group changes nothing else: what else is told of
# its routes, their order, and which route answers a request are as without it.
# It is one value beside the list it holds, so it costs a request nothing for
# each route. It takes no refusals and no headers of its own: the type of
# `T.refuses` or `T.sends` of one says so, and what is served can't hold that.
import Base
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x378b2040883422522511f5be27114c6b/src/shape.bend as S
import 0x378b2040883422522511f5be27114c6b/src/check.bend as Check
import ../main.bend as T
import ../src/input.bend as I
import ../src/document.bend as D
import ../src/route.bend as R
import ../src/declared.bend as Declared

# LAW: a route's operation has its group as its only tag, when it is in one
law group_told:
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
  {Check.member(D.operation(D.Doc{verb, path, id, says, inputs, status,
    answer, refused, sends, tag}), "tags")
    == Bool.pick(Maybe<&2, Value.Json>, String.is_empty(tag), None{},
      Some{Json.arr([Json.str(tag)])}) : Maybe<&2, Value.Json>}

# LAW: what is told of a group's routes is what is told of them without it, in
# their place among the others, each put in the group
law routes_grouped:
  for +tag: String
  for routes: List<&1, R.Route<R.Sound{}>>
  for after: List<&1, R.Route<R.Sound{}>>
  {R.docs(List.append(&1, R.Route<R.Sound{}>, T.tagged(tag, routes), after))
    == List.append(&2, D.Doc, D.tagging(tag, R.docs(routes)), R.docs(after))
    : List<&2, D.Doc>}

# LAW: putting a route in a group names it when it has no name, and changes
# nothing else of it
law route_grouped:
  for +verb: String
  for +path: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for +refused: List<&2, Declared.Refusal()>
  for +sends: List<&2, Declared.Sent()>
  for +had: String
  for +tag: String
  for +more: List<&2, D.Doc>
  {D.tagging(tag, D.Doc{verb, path, id, says, inputs, status, answer, refused,
      sends, had} <> more)
    == D.Doc{verb, path, id, says, inputs, status, answer, refused, sends,
      Bool.pick(String, String.is_empty(had), tag, had)}
      <> D.tagging(tag, more) : List<&2, D.Doc>}

# LAW: of one group inside another the inner name stands, unless it is `""`
law inner_stands:
  for +outer: String
  for +inner: String
  for +docs: List<&2, D.Doc>
  {D.tagging(outer, D.tagging(inner, docs))
    == D.tagging(Bool.pick(String, String.is_empty(inner), outer, inner), docs)
    : List<&2, D.Doc>}

# LAW: `""` names no group
law unnamed_group:
  for +docs: List<&2, D.Doc>
  {D.tagging("", docs) == docs : List<&2, D.Doc>}

# LAW: a request finds the same route, or the same methods, with a group as
# without it
law found_the_same:
  for +tag: String
  for routes: List<&1, R.Route<R.Sound{}>>
  for after: List<&1, R.Route<R.Sound{}>>
  for +verb: String
  for +parts: List<&2, String>
  for +seen: List<&2, String>
  {R.find(List.append(&1, R.Route<R.Sound{}>, T.tagged(tag, routes), after),
      verb, parts, seen)
    == R.find(List.append(&1, R.Route<R.Sound{}>, routes, after), verb, parts,
      seen) : R.Found}

# LAW: a group takes no refusals of its own
law no_refusals:
  for +refused: List<&2, Declared.Refusal()>
  for +tag: String
  for routes: List<&1, R.Route<R.Sound{}>>
  {T.Refused(refused, R.Group{tag, routes})
    == R.RefusalsDeclaredWrong{"a group takes no refusals: give them to its routes"}
    : R.Declaration}

# LAW: nor headers
law no_headers:
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  for routes: List<&1, R.Route<R.Sound{}>>
  {T.Declaring(sends, R.Group{tag, routes})
    == R.HeadersDeclaredWrong{"a group takes no headers: give them to its routes"}
    : R.Declaration}
