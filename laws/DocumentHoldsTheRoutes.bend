# The document at /openapi.json holds the routes there are and no others, of
# those that OpenAPI has a place for: a route whose path starts with "/" and
# whose method is GET, PUT, POST, DELETE, OPTIONS, PATCH or TRACE, in capitals.
# Any other, such as the `*` of `OPTIONS *`, a method of your own or HEAD (which
# is answered as GET, so that such a route never runs), is left out, for the
# document would not be one of OpenAPI with it. OpenAPI takes paths that differ
# only in the names of their inputs, such as /users/{id} and /users/{name}, for
# one, as the server does: they are one path in the document, that of the first
# such route. So a path is in it exactly when it is the first of those alike,
# and under a path a method is exactly when a route of a path alike has that
# method, with what is told of the first, the one that answers
# (laws/FirstRouteAnswers.bend), its path inputs under the names in that path.
# Nothing else of it is renamed. Every route's path is told of under one that is
# there. No two operations may have one operationId, so of the routes with the
# same name for programs the first has it and the others are told of without. What is told of a route is what
# it was declared with, and its inputs are those its handler gets. That no name
# is in an object twice is ezschema's law (NamesComeOnce).
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/http.bend as Http
import ezjson@1.15.0.0/src/value.bend as Value
import 0x378b2040883422522511f5be27114c6b/src/shape.bend as S
import 0x378b2040883422522511f5be27114c6b/src/check.bend as Check
import 0x378b2040883422522511f5be27114c6b/src/object.bend as Object
import 0x378b2040883422522511f5be27114c6b/src/declared.bend as Shapes
import ezjson@1.15.0.0/main.bend as Json
import ./defs/Documents.bend as Defs
import ../main.bend as T
import ../src/input.bend as I
import ../src/document.bend as D
import ../src/route.bend as R
import ../src/declared.bend as Declared

# LAW: a GET of /openapi.json is answered with the document of all routes
law document_served:
  for title: String
  for version: String
  for routes: List<&1, R.Route<R.Sound{}>>
  for headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  {R.serve(title, version, routes, "GET", "/openapi.json", headers, body)
    == IO.pure(Http.Reply, R.reply(R.Said{200,
      D.document(title, version, R.docs(routes))})) : IO(Http.Reply)}

# LAW: any other method but HEAD is told that it isn't one of its
law document_only_got:
  for title: String
  for version: String
  for routes: List<&1, R.Route<R.Sound{}>>
  for +method: String
  for headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  for +other: {String.eq(R.verb(method), "GET") == False{} : Bool}
  {R.serve(title, version, routes, method, "/openapi.json", headers, body)
    == IO.pure(Http.Reply, R.not_allowed(["GET"])) : IO(Http.Reply)}

# LAW: a route made of a doc is told of as that doc, before those after it
law docs_made:
  for +doc: D.Doc
  for run: R.Asked -> IO(R.Said)
  for more: List<&1, R.Route<R.Sound{}>>
  {R.docs(R.made(R.Sound{}, doc, run) <> more) == doc <> R.docs(more)
    : List<&2, D.Doc>}

# LAW: to who asks which route a request is for too
law told_made:
  for +doc: D.Doc
  for run: R.Asked -> IO(R.Said)
  for more: List<&1, R.Route<R.Sound{}>>
  for -rest: List<&2, D.Doc>
  {R.told(R.made(R.Sound{}, doc, run) <> more, rest)
    == doc <> R.told(more, rest) : List<&2, D.Doc>}

# LAW: what is told of a route is what it is declared with, and what it does is
# done with the same inputs, status and answer
law route_told:
  for verb: String
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for handler: I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  {T.route(verb, path, id, says, inputs, status, answer, handler)
    == R.made(T.routed(Declared.refused(status, path, inputs, answer)),
      D.Doc{verb, path, id, says, inputs, status, answer, [], [], ""},
      asked => T.on(inputs, status, answer, handler, asked))
    : R.Route<T.routed(Declared.refused(status, path, inputs, answer))>}

# LAW: `get` is a route of GET that answers 200
law get_told:
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for handler: I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  {T.get(path, id, says, inputs, answer, handler)
    == T.route("GET", path, id, says, inputs, 200, answer, handler)
    : R.Route<T.routed(Declared.trouble(path, inputs, answer))>}

# LAW: and `post` one of POST
law post_told:
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for handler: I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  {T.post(path, id, says, inputs, answer, handler)
    == T.route("POST", path, id, says, inputs, 200, answer, handler)
    : R.Route<T.routed(Declared.trouble(path, inputs, answer))>}

# LAW: `put` one of PUT
law put_told:
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for handler: I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  {T.put(path, id, says, inputs, answer, handler)
    == T.route("PUT", path, id, says, inputs, 200, answer, handler)
    : R.Route<T.routed(Declared.trouble(path, inputs, answer))>}

# LAW: `patch` one of PATCH
law patch_told:
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for handler: I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  {T.patch(path, id, says, inputs, answer, handler)
    == T.route("PATCH", path, id, says, inputs, 200, answer, handler)
    : R.Route<T.routed(Declared.trouble(path, inputs, answer))>}

# LAW: and `delete` one of DELETE that answers 204, with a record of no fields
# for the answer, which a 204 doesn't send
law delete_told:
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for handler: I.Takes(inputs, IO(T.Reply<S.Of(T.record([]))>))
  {T.delete(path, id, says, inputs, handler)
    == T.route("DELETE", path, id, says, inputs, 204, T.record([]), handler)
    : R.Route<T.routed(Declared.trouble(path, inputs, T.record([])))>}

# LAW: the routes that are told of are those that have a place, in their order
law listed_exactly:
  for +docs: List<&2, D.Doc>
  {D.listed(docs) == Defs.placed(docs) : List<&2, D.Doc>}

# LAW: the document's paths are those of these routes
law paths_there:
  for title: String
  for version: String
  for +docs: List<&2, D.Doc>
  {Check.member(D.document(title, version, docs), "paths")
    == Some{Object.object(D.paths(D.once_ids(D.listed(docs), Nil{}),
      D.once_ids(D.listed(docs), Nil{})))} : Maybe<&2, Value.Json>}

# LAW: a path is there exactly when it is the first of the routes' alike
law path_there:
  for +docs: List<&2, D.Doc>
  for +path: String
  {Check.member(Object.object(D.paths(docs, docs)), path)
    == Bool.pick(Maybe<&2, Value.Json>, Defs.is_there(docs, path),
      Some{Object.object(D.in.path(docs, path))}, None{})
    : Maybe<&2, Value.Json>}

# LAW: a method is under it exactly when a route of a path alike has it, and
# says what is told of the first
law method_there:
  for +docs: List<&2, D.Doc>
  for +path: String
  for +verb: String
  {Check.member(Object.object(D.in.path(docs, path)), verb)
    == Defs.first_route(docs, path, verb) : Maybe<&2, Value.Json>}

# LAW: every route's path is told of under one that is there
law route_stands:
  for +docs: List<&2, D.Doc>
  for +path: String
  for +has: {Defs.has_path(docs, path) == True{} : Bool}
  {Defs.is_there(docs, D.told_as(docs, path)) == True{} : Bool}

# LAW: and that one differs from it in the names at most
law told_alike:
  for +docs: List<&2, D.Doc>
  for +path: String
  {Defs.alike(D.told_as(docs, path), path) == True{} : Bool}

# LAW: under another path only the names of the path inputs are others: those of
# the route's path become those of that one
law under_told:
  for +path: String
  for +verb: String
  for +at: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for +refused: List<&2, Declared.Refusal()>
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  {D.under(path, D.Doc{verb, at, id, says, inputs, status, answer, refused, sends, tag})
    == D.Doc{verb, at, id, says,
      D.renaming(Declared.slots(String.split(at, '/')),
        Declared.slots(String.split(path, '/')), inputs), status, answer, refused, sends, tag}
    : D.Doc}

# LAW: under its own, a route is told of as it is declared
law under_own:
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
  {D.under(path, D.Doc{verb, path, id, says, inputs, status, answer, refused, sends, tag})
    == D.Doc{verb, path, id, says, inputs, status, answer, refused, sends, tag} : D.Doc}

# LAW: renaming changes the name of an input in the path and nothing else
law input_renamed:
  for +from: List<&2, String>
  for +to: List<&2, String>
  for +place: I.Place
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +shape: S.Shape
  for +more: List<&2, I.Input>
  {D.renaming(from, to, I.Input{place, S.Field{name, says, presence, shape}}
    <> more)
    == I.Input{place, S.Field{Bool.pick(String, I.same(place, I.Path{}),
        D.renamed(from, to, name), name), says, presence, shape}}
      <> D.renaming(from, to, more) : List<&2, I.Input>}

# LAW: a name becomes the one at its place
law name_moved:
  for +one: String
  for +other: String
  for +from: List<&2, String>
  for +to: List<&2, String>
  {D.renamed(one <> from, other <> to, one) == other : String}

# LAW: which is looked for past the names that are not it
law name_past:
  for +one: String
  for +other: String
  for +from: List<&2, String>
  for +to: List<&2, String>
  for +name: String
  for +differ: {String.eq(one, name) == False{} : Bool}
  {D.renamed(one <> from, other <> to, name) == D.renamed(from, to, name)
    : String}

# LAW: a route keeps its name for programs when none before it has it, and else
# has none; nothing else of it changes
law id_once:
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
  for +more: List<&2, D.Doc>
  for +seen: List<&2, String>
  {D.once_ids(D.Doc{verb, path, id, says, inputs, status, answer, refused, sends, tag} <> more, seen)
    == D.Doc{verb, path, Bool.pick(String, Shapes.has(id, seen), "", id), says,
        inputs, status, answer, refused, sends, tag} <> D.once_ids(more, id <> seen)
    : List<&2, D.Doc>}

# LAW: a route's operation has its name for programs, when it has one
law id_told:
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
    answer, refused, sends, tag}), "operationId")
    == Bool.pick(Maybe<&2, Value.Json>, String.is_empty(id), None{},
      Some{Json.str(id)}) : Maybe<&2, Value.Json>}
