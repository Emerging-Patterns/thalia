# proofs of laws/DocumentTellsTheGroups.bend
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/shape.bend as S
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/object.bend as Object
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/check.bend as Check
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/json_schema.bend as J
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/facts/objects.bend as Objects
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/facts/defs/objects.bend as Members
import ../laws/DocumentTellsTheGroups.bend as Laws
import ../src/document.bend as D
import ../src/route.bend as R
import ./lemmas/Grouped.bend as Grouped
import ./lemmas/Operations.bend as Operations

# nothing after an operation's name for programs is its `tags`
law no_tags:
  for +has: Bool
  for +says: String
  for +params: List<&2, Value.Json>
  for +fields: List<&2, S.Field>
  for +responses: Value.Json
  {Members.first_of(Operations.members(has, says, params, fields, responses),
    "tags") == None{} : Maybe<&2, Value.Json>}

def no_tags(has, says, params, fields, responses):
  match has params fields:
    case True{} Nil{} Nil{}:
      {==}
    case True{} Nil{} Con{_, _}:
      {==}
    case True{} Con{_, _} Nil{}:
      {==}
    case True{} Con{_, _} Con{_, _}:
      {==}
    case False{} Nil{} Nil{}:
      {==}
    case False{} Nil{} Con{_, _}:
      {==}
    case False{} Con{_, _} Nil{}:
      {==}
    case False{} Con{_, _} Con{_, _}:
      {==}

# the group comes first, when there is one
law tags_first:
  for +tag: String
  for +rest: List<&2, Object.Member()>
  for +none: {Members.first_of(rest, "tags") == None{} : Maybe<&2, Value.Json>}
  {Members.first_of(List.append(&2, Object.Member(), D.grouped(tag), rest),
      "tags")
    == Bool.pick(Maybe<&2, Value.Json>, String.is_empty(tag), None{},
      Some{Json.arr([Json.str(tag)])}) : Maybe<&2, Value.Json>}

def tags_first(tag, rest, none):
  match tag:
    case SNil{}:
      none
    case SCon{_, _}:
      {==}

def Laws.group_told(
  _verb,
  _path,
  id,
  says,
  inputs,
  status,
  answer,
  refused,
  sends,
  tag
):
  +has = Bool.not(String.is_empty(says))
  +responses = Object.object(D.noted(sends, List.append(&2, Object.Member(),
    D.own(status, answer, inputs, refused), D.declared(refused))))
  +named = Bool.not(String.is_empty(id))
  +members = Operations.members(has, says, D.parameters(inputs),
    D.bodies(inputs), responses)
  +rest = List.append(&2, Object.Member(),
    J.when(named, [("operationId", Json.str(id))]), members)
  +all = List.append(&2, Object.Member(), D.grouped(tag), rest)
  Equal.trans(Maybe<&2, Value.Json>, Check.member(Object.object(all), "tags"),
    Members.first_of(all, "tags"),
    Bool.pick(Maybe<&2, Value.Json>, String.is_empty(tag), None{},
      Some{Json.arr([Json.str(tag)])}),
    Objects.object_first(all, "tags"),
    tags_first(tag, rest, Equal.trans(Maybe<&2, Value.Json>,
      Members.first_of(rest, "tags"), Members.first_of(members, "tags"), None{},
      Operations.past_id(named, id, members, "tags", {==}),
      no_tags(has, says, D.parameters(inputs), D.bodies(inputs), responses))))

def Laws.routes_grouped(_tag, _routes, _after):
  {==}

def Laws.route_grouped(
  _verb,
  _path,
  _id,
  _says,
  _inputs,
  _status,
  _answer,
  _refused,
  _sends,
  _had,
  _tag,
  _more
):
  {==}

# a route's name after two groups is that after the one that stands
law twice:
  for +had: String
  for +outer: String
  for +inner: String
  {Bool.pick(String, String.is_empty(Bool.pick(String, String.is_empty(had),
      inner, had)), outer, Bool.pick(String, String.is_empty(had), inner, had))
    == Bool.pick(String, String.is_empty(had), Bool.pick(String,
      String.is_empty(inner), outer, inner), had) : String}

def twice(had, outer, inner):
  match had inner:
    case SNil{} _:
      {==}
    case SCon{_, _} _:
      {==}

def Laws.inner_stands(outer, inner, docs):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+verb, +path, +id, +says, +inputs, +status, +answer, +refused,
        +sends, +had}, +more}:
      +stands = {Bool.pick(String, String.is_empty(inner), outer, inner)
        : String}
      %Equal.sym(String, Bool.pick(String, String.is_empty(Bool.pick(String,
          String.is_empty(had), inner, had)), outer,
          Bool.pick(String, String.is_empty(had), inner, had)),
        Bool.pick(String, String.is_empty(had), stands, had),
        twice(had, outer, inner)) :
        {D.Doc{verb, path, id, says, inputs, status, answer, refused, sends, _}
            <> D.tagging(outer, D.tagging(inner, more))
          == D.Doc{verb, path, id, says, inputs, status, answer, refused, sends,
            Bool.pick(String, String.is_empty(had), stands, had)}
            <> D.tagging(stands, more) : List<&2, D.Doc>}
      %Equal.sym(List<&2, D.Doc>, D.tagging(outer, D.tagging(inner, more)),
        D.tagging(stands, more), Laws.inner_stands(outer, inner, more)) :
        {D.Doc{verb, path, id, says, inputs, status, answer, refused, sends,
            Bool.pick(String, String.is_empty(had), stands, had)} <> _
          == D.Doc{verb, path, id, says, inputs, status, answer, refused, sends,
            Bool.pick(String, String.is_empty(had), stands, had)}
            <> D.tagging(stands, more) : List<&2, D.Doc>}
      {==}

# `""` leaves a route's name as it is
law unnamed:
  for +had: String
  {Bool.pick(String, String.is_empty(had), "", had) == had : String}

def unnamed(had):
  match had:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

def Laws.unnamed_group(docs):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+verb, +path, +id, +says, +inputs, +status, +answer, +refused,
        +sends, +had}, +more}:
      %Equal.sym(String, Bool.pick(String, String.is_empty(had), "", had), had,
        unnamed(had)) :
        {D.Doc{verb, path, id, says, inputs, status, answer, refused, sends, _}
            <> D.tagging("", more)
          == D.Doc{verb, path, id, says, inputs, status, answer, refused, sends,
            had} <> more : List<&2, D.Doc>}
      %Equal.sym(List<&2, D.Doc>, D.tagging("", more), more,
        Laws.unnamed_group(more)) :
        {D.Doc{verb, path, id, says, inputs, status, answer, refused, sends,
            had} <> _
          == D.Doc{verb, path, id, says, inputs, status, answer, refused, sends,
            had} <> more : List<&2, D.Doc>}
      {==}

def Laws.found_the_same(_tag, routes, after, verb, parts, seen):
  Grouped.joined(routes, after, verb, parts, seen, saw => R.Elsewhere{saw})

def Laws.no_refusals(_refused, _tag, _routes):
  {==}

def Laws.no_headers(_sends, _tag, _routes):
  {==}
