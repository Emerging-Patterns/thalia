# proofs of laws/DocumentHoldsTheRoutes.bend
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ezjson@1.15.0.0/src/value.bend as Value
import 0x378b2040883422522511f5be27114c6b/src/check.bend as Check
import 0x378b2040883422522511f5be27114c6b/src/facts/bools.bend as Bools
import 0x378b2040883422522511f5be27114c6b/src/facts/objects.bend as Objects
import 0x378b2040883422522511f5be27114c6b/src/facts/text.bend as Text
import 0x378b2040883422522511f5be27114c6b/src/object.bend as Object
import 0x378b2040883422522511f5be27114c6b/src/facts/defs/objects.bend as Members
import ../laws/DocumentHoldsTheRoutes.bend as Laws
import ../laws/defs/Documents.bend as Defs
import 0x378b2040883422522511f5be27114c6b/src/json_schema.bend as J
import ../src/input.bend as I
import ../src/declared.bend as Declared
import ./lemmas/Paths.bend as Paths
import ./lemmas/Operations.bend as Operations
import ezjson@1.15.0.0/main.bend as Json
import 0x378b2040883422522511f5be27114c6b/src/shape.bend as S
import ../src/document.bend as D
import ../src/route.bend as R

def Laws.document_served(_title, _version, _routes, _headers, _body):
  {==}

def Laws.document_only_got(title, version, routes, method, headers, body, other):
  %Equal.sym(Bool, String.eq(R.verb(method), "GET"), False{}, other) :
    {R.serve.on(True{}, _, said => R.reply(said),
      docs => D.document(title, version, docs), routes, R.verb(method),
      "/openapi.json", (headers, body)) == IO.pure(Http.Reply, R.not_allowed(["GET"]))
      : IO(Http.Reply)}
  {==}

def Laws.docs_made(doc, _run, _more):
  match doc:
    case D.Doc{_, _, _, _, _, _, _, _, _, _}:
      {==}

def Laws.told_made(doc, _run, _more, _rest):
  match doc:
    case D.Doc{_, _, _, _, _, _, _, _, _, _}:
      {==}

def Laws.route_told(
  _verb,
  _path,
  _id,
  _says,
  _inputs,
  _status,
  _answer,
  _handler
):
  {==}

def Laws.get_told(_path, _id, _says, _inputs, _answer, _handler):
  {==}

def Laws.post_told(_path, _id, _says, _inputs, _answer, _handler):
  {==}

def Laws.put_told(_path, _id, _says, _inputs, _answer, _handler):
  {==}

def Laws.patch_told(_path, _id, _says, _inputs, _answer, _handler):
  {==}

def Laws.delete_told(_path, _id, _says, _inputs, _handler):
  {==}

# a route before others that are the same, told of or not
law listed_one:
  for +cond: Bool
  for +doc: D.Doc
  for +more: List<&2, D.Doc>
  for +others: List<&2, D.Doc>
  for +ih: {more == others : List<&2, D.Doc>}
  {I.with(D.Doc, cond, doc, more)
    == Bool.pick(List<&2, D.Doc>, cond, doc <> others, others)
    : List<&2, D.Doc>}

def listed_one(cond, doc, more, others, ih):
  match cond:
    case True{}:
      Equal.cong(List<&2, D.Doc>, List<&2, D.Doc>, xx => doc <> xx, more,
        others, ih)
    case False{}:
      ih

def Laws.listed_exactly(docs):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+verb, +path, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      listed_one(Bool.and(String.starts_with(path, "/"), Defs.is_told(verb)),
        D.Doc{verb, path, id, says, inputs, status, answer, refused, sends, tag}, D.listed(more),
        Defs.placed(more), Laws.listed_exactly(more))

def Laws.paths_there(title, version, docs):
  %Paths.unique(D.listed(docs)) :
    {Check.member(D.document(title, version, docs), "paths")
      == Some{Object.object(D.paths(_, _))} : Maybe<&2, Value.Json>}
  %Paths.pathed(D.unique(D.listed(docs))) :
    {Check.member(D.document(title, version, docs), "paths")
      == Some{_} : Maybe<&2, Value.Json>}
  {==}

# a member that is there or not, before others
law with_first:
  for +cond: Bool
  for +other: String
  for +value: Value.Json
  for +more: List<&2, Object.Member()>
  for +name: String
  for +rest: Maybe<&2, Value.Json>
  for +ih: {Members.first_of(more, name) == rest : Maybe<&2, Value.Json>}
  {Members.first_of(I.with(Object.Member(), cond, (other, value), more), name)
    == Bool.pick(Maybe<&2, Value.Json>,
      Bool.and(cond, String.eq(other, name)), Some{value}, rest)
    : Maybe<&2, Value.Json>}

def with_first(cond, other, value, more, name, rest, ih):
  match cond:
    case True{}:
      Equal.cong(Maybe<&2, Value.Json>, Maybe<&2, Value.Json>,
        xx => Bool.pick(Maybe<&2, Value.Json>, String.eq(other, name),
          Some{value}, xx), Members.first_of(more, name), rest, ih)
    case False{}:
      ih

# the first method of a path is that of the first route that has it
law method_first:
  for +docs: List<&2, D.Doc>
  for +path: String
  for +verb: String
  {Members.first_of(D.in.path(docs, path), verb)
    == Defs.first_route(docs, path, verb) : Maybe<&2, Value.Json>}

def method_first(docs, path, verb):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      %Equal.sym(Bool, D.alike(at, path), Defs.alike(at, path),
        Paths.alike_same(at, path)) :
        {Members.first_of(I.with(Object.Member(), _, (String.to_lower(of),
          D.operation(D.under(path,
            D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}))),
          D.in.path(more, path)), verb)
          == Defs.first_route(D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
            <> more, path, verb) : Maybe<&2, Value.Json>}
      with_first(Defs.alike(at, path), String.to_lower(of),
        D.operation(D.under(path,
          D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag})),
        D.in.path(more, path), verb, Defs.first_route(more, path, verb),
        method_first(more, path, verb))

def Laws.method_there(docs, path, verb):
  Equal.trans(Maybe<&2, Value.Json>,
    Check.member(Object.object(D.in.path(docs, path)), verb),
    Members.first_of(D.in.path(docs, path), verb),
    Defs.first_route(docs, path, verb),
    Objects.object_first(D.in.path(docs, path), verb),
    method_first(docs, path, verb))

# a path before others, once it is named whether it is the one
law path_one:
  for +same: Bool
  for +at: String
  for +path: String
  for +all: List<&2, D.Doc>
  for +others: Bool
  for +rest: Maybe<&2, Value.Json>
  for +ee: {String.eq(at, path) == same : Bool}
  for +ih: {rest == Bool.pick(Maybe<&2, Value.Json>, others,
    Some{Object.object(D.in.path(all, path))}, None{}) : Maybe<&2, Value.Json>}
  {Bool.pick(Maybe<&2, Value.Json>, same, Some{Object.object(D.in.path(all, at))},
    rest) == Bool.pick(Maybe<&2, Value.Json>, Bool.or(same, others),
      Some{Object.object(D.in.path(all, path))}, None{}) : Maybe<&2, Value.Json>}

def path_one(same, at, path, all, others, rest, ee, ih):
  match same:
    case True{}:
      Equal.cong(String, Maybe<&2, Value.Json>,
        xx => Some{Object.object(D.in.path(all, xx))}, at, path,
        Text.text_equal(at, path, ee))
    case False{}:
      ih

# the first of a path is there when a route is told of under it
law path_first:
  for +docs: List<&2, D.Doc>
  for +all: List<&2, D.Doc>
  for +path: String
  {Members.first_of(D.paths(docs, all), path) == Bool.pick(Maybe<&2, Value.Json>,
    Paths.keyed(docs, all, path), Some{Object.object(D.in.path(all, path))},
    None{}) : Maybe<&2, Value.Json>}

def path_first(docs, all, path):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      path_one(String.eq(D.told_as(all, at), path), D.told_as(all, at), path,
        all, Paths.keyed(more, all, path),
        Members.first_of(D.paths(more, all), path), {==},
        path_first(more, all, path))

def Laws.path_there(docs, path):
  %Paths.keyed_there(docs, path) :
    {Check.member(Object.object(D.paths(docs, docs)), path)
      == Bool.pick(Maybe<&2, Value.Json>, _,
        Some{Object.object(D.in.path(docs, path))}, None{})
      : Maybe<&2, Value.Json>}
  Equal.trans(Maybe<&2, Value.Json>,
    Check.member(Object.object(D.paths(docs, docs)), path),
    Members.first_of(D.paths(docs, docs), path),
    Bool.pick(Maybe<&2, Value.Json>, Paths.keyed(docs, docs, path),
      Some{Object.object(D.in.path(docs, path))}, None{}),
    Objects.object_first(D.paths(docs, docs), path),
    path_first(docs, docs, path))

def Laws.route_stands(docs, path, has):
  Paths.stands(docs, path, has)

def Laws.told_alike(docs, path):
  Paths.told_alike(docs, path)

def Laws.under_told(_path, _verb, _at, _id, _says, _inputs, _status, _answer, _refused, sends, _tag):
  {==}

def Laws.under_own(verb, path, id, says, inputs, status, answer, refused, sends, tag):
  Equal.cong(List<&2, I.Input>, D.Doc,
    xx => D.Doc{verb, path, id, says, xx, status, answer, refused, sends, tag},
    D.renaming(Declared.slots(String.split(path, '/')),
      Declared.slots(String.split(path, '/')), inputs), inputs,
    Paths.renaming_own(Declared.slots(String.split(path, '/')), inputs))

def Laws.input_renamed(
  _from,
  _to,
  place,
  _name,
  _says,
  _presence,
  _shape,
  _more
):
  match place:
    case I.Path{}:
      {==}
    case I.Query{}:
      {==}
    case I.Header{}:
      {==}
    case I.Cookie{}:
      {==}
    case I.Body{}:
      {==}

def Laws.name_moved(one, other, from, to):
  %Equal.sym(Bool, String.eq(one, one), True{}, Text.text_same(one)) :
    {D.or_else(String, _, other, _u => D.renamed(from, to, one)) == other
      : String}
  {==}

def Laws.name_past(one, other, from, to, name, differ):
  %Equal.sym(Bool, String.eq(one, name), False{}, differ) :
    {D.or_else(String, _, other, _u => D.renamed(from, to, name))
      == D.renamed(from, to, name) : String}
  {==}

def Laws.id_once(_verb, _path, _id, _says, _inputs, _status, _answer, _refused, sends, _tag, _more, _seen):
  {==}

# nothing after its name for programs is one
law no_other_id:
  for +has: Bool
  for +says: String
  for +params: List<&2, Value.Json>
  for +fields: List<&2, S.Field>
  for +responses: Value.Json
  {Members.first_of(Operations.members(has, says, params, fields, responses),
    "operationId") == None{} : Maybe<&2, Value.Json>}

def no_other_id(has, says, params, fields, responses):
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

# the name comes first, when there is one
law id_first:
  for +id: String
  for +rest: List<&2, Object.Member()>
  for +none: {Members.first_of(rest, "operationId") == None{}
    : Maybe<&2, Value.Json>}
  {Members.first_of(List.append(&2, Object.Member(),
      J.when(Bool.not(String.is_empty(id)), [("operationId", Json.str(id))]),
      rest), "operationId")
    == Bool.pick(Maybe<&2, Value.Json>, String.is_empty(id), None{},
      Some{Json.str(id)}) : Maybe<&2, Value.Json>}

def id_first(id, rest, none):
  match id:
    case SNil{}:
      none
    case SCon{_, _}:
      {==}

def Laws.id_told(_verb, _path, id, says, inputs, status, answer, refused, sends, tag):
  +named = Bool.not(String.is_empty(id))
  +rest = Operations.members(Bool.not(String.is_empty(says)), says,
    D.parameters(inputs), D.bodies(inputs),
    Object.object(D.noted(sends, List.append(&2, Object.Member(),
    D.own(status, answer, inputs, refused), D.declared(refused)))))
  +all = List.append(&2, Object.Member(),
    J.when(named, [("operationId", Json.str(id))]), rest)
  Equal.trans(Maybe<&2, Value.Json>,
    Check.member(Object.object(List.append(&2, Object.Member(), D.grouped(tag), all)), "operationId"),
    Members.first_of(all, "operationId"),
    Bool.pick(Maybe<&2, Value.Json>, String.is_empty(id), None{},
      Some{Json.str(id)}),
    Operations.past_tags(tag, all, "operationId", {==}),
    id_first(id, rest, no_other_id(Bool.not(String.is_empty(says)), says,
      D.parameters(inputs), D.bodies(inputs),
      Object.object(D.noted(sends, List.append(&2, Object.Member(),
    D.own(status, answer, inputs, refused), D.declared(refused)))))))
