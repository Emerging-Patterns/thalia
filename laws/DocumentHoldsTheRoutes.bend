# The document at /openapi.json holds the routes there are and no others: a path
# is in it exactly when a route has that path, and under a path a method is
# exactly when a route has both, with what is told of the first such route, the
# one that answers (laws/FirstRouteAnswers.bend). What is told of a route is what
# it was declared with, and its inputs are those its handler gets. That no name
# is in an object twice is ezschema's law (NamesComeOnce).
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.45.0.0/src/http.bend as Http
import ezjson@1.10.0.0/src/value.bend as Value
import 0xa3bd90e7b67e3adaedd3d8710b548541/src/shape.bend as S
import 0xa3bd90e7b67e3adaedd3d8710b548541/src/check.bend as Check
import 0xa3bd90e7b67e3adaedd3d8710b548541/src/object.bend as Object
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
  for routes: List<&1, R.Route>
  for headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  {R.serve(title, version, routes, "GET", "/openapi.json", headers, body)
    == IO.pure(Http.Reply, R.reply(R.Said{200,
      D.document(title, version, R.docs(routes))})) : IO(Http.Reply)}

# LAW: any other method but HEAD is told that it isn't one of its
law document_only_got:
  for title: String
  for version: String
  for routes: List<&1, R.Route>
  for +method: String
  for headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  for +other: {String.eq(R.verb(method), "GET") == False{} : Bool}
  {R.serve(title, version, routes, method, "/openapi.json", headers, body)
    == IO.pure(Http.Reply, R.not_allowed(["GET"])) : IO(Http.Reply)}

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
  for handler: T.Handler(Declared.trouble(path, inputs, answer), inputs, answer)
  {T.route(verb, path, id, says, inputs, status, answer, handler)
    == R.Route{D.Doc{verb, path, id, says, inputs, status, answer},
      T.does(Declared.trouble(path, inputs, answer), inputs, status, answer,
        handler)} : R.Route}

# LAW: `get` is a route of GET that answers 200
law get_told:
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for handler: T.Handler(Declared.trouble(path, inputs, answer), inputs, answer)
  {T.get(path, id, says, inputs, answer, handler)
    == T.route("GET", path, id, says, inputs, 200, answer, handler) : R.Route}

# LAW: and `post` one of POST
law post_told:
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for handler: T.Handler(Declared.trouble(path, inputs, answer), inputs, answer)
  {T.post(path, id, says, inputs, answer, handler)
    == T.route("POST", path, id, says, inputs, 200, answer, handler) : R.Route}

# LAW: the document's paths are those of the routes
law paths_there:
  for title: String
  for version: String
  for +docs: List<&2, D.Doc>
  {Check.member(D.document(title, version, docs), "paths")
    == Some{Object.object(D.paths(docs, docs))} : Maybe<&2, Value.Json>}

# LAW: a path is there exactly when a route has it
law path_there:
  for +docs: List<&2, D.Doc>
  for +path: String
  {Check.member(Object.object(D.paths(docs, docs)), path)
    == Bool.pick(Maybe<&2, Value.Json>, Defs.has_path(docs, path),
      Some{Object.object(D.in.path(docs, path))}, None{})
    : Maybe<&2, Value.Json>}

# LAW: a method is under it exactly when a route has both, and says what is told
# of the first
law method_there:
  for +docs: List<&2, D.Doc>
  for +path: String
  for +verb: String
  {Check.member(Object.object(D.in.path(docs, path)), verb)
    == Defs.first_route(docs, path, verb) : Maybe<&2, Value.Json>}
