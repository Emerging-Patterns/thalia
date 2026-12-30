# A request is answered by the first route, in the order they are listed, that
# has its path and its method. When none has: 405 when some route has the path,
# which is then known under another method only, and 404 when none has that
# either. /openapi.json is the document's (laws/DocumentHoldsTheRoutes.bend).
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.39.0.0/src/http.bend as Http
import ezhttp@0.39.0.0/src/qs.bend as Qs
import ezjson@1.10.0.0/main.bend as Json
import 0xb47e1897812b9b77e9549ab9c7276b88/src/shape.bend as S
import ./defs/Finding.bend as Defs
import ../src/input.bend as I
import ../src/document.bend as D
import ../src/route.bend as R

# LAW: a route with this path and method is found when none before it has both,
# whatever is after it
law first_found:
  for before: List<&1, R.Route>
  for +verb: String
  for +path: String
  for id: String
  for says: String
  for inputs: List<&2, I.Input>
  for status: U32
  for answer: S.Shape
  for run: R.Asked -> IO(R.Said)
  for after: List<&1, R.Route>
  for +parts: List<&2, String>
  for +pairs: List<&2, Qs.Kv()>
  for +seen: Bool
  for +none: {Defs.any_answers(before, verb, parts) == False{} : Bool}
  for +has: {R.slots(String.split(path, '/'), parts) == Some{pairs}
    : Maybe<&2, List<&2, Qs.Kv()>>}
  {R.find(List.append(&1, R.Route, before,
    R.Route{D.Doc{verb, path, id, says, inputs, status, answer}, run} <> after),
    verb, parts, seen) == R.Here{run, pairs} : R.Found}

# LAW: when none has both, it is known whether some route has the path
law none_found:
  for routes: List<&1, R.Route>
  for +verb: String
  for +parts: List<&2, String>
  for +seen: Bool
  for +none: {Defs.any_answers(routes, verb, parts) == False{} : Bool}
  {R.find(routes, verb, parts, seen)
    == R.Elsewhere{Bool.or(seen, Defs.any_known(routes, parts))} : R.Found}

# LAW: a request for another path than the document's is answered by the route
# that is found for it
law found_answers:
  for title: String
  for version: String
  for routes: List<&1, R.Route>
  for +method: String
  for +target: String
  for body: Bytes.Bytes
  for +other: {String.eq(Qs.target.path(target), "/openapi.json") == False{}
    : Bool}
  {R.serve(title, version, routes, method, target, body)
    == R.answer(R.find(routes, R.verb(method),
      R.parts(String.split(Qs.target.path(target), '/')), False{}),
      Qs.parse(Qs.target.query(target)), body) : IO(Http.Reply)}

# LAW: with what it is asked, and nothing else
law here_answers:
  for run: R.Asked -> IO(R.Said)
  for path: List<&2, Qs.Kv()>
  for query: List<&2, Qs.Kv()>
  for body: Bytes.Bytes
  {R.answer(R.Here{run, path}, query, body)
    == IO.bind(R.Said, Http.Reply, run(R.Asked{path, query, body}),
      said => IO.pure(Http.Reply, R.reply(said))) : IO(Http.Reply)}

# LAW: a path that is known under another method only is 405, any other 404
law else_refused:
  for +known: Bool
  for query: List<&2, Qs.Kv()>
  for body: Bytes.Bytes
  {R.answer(R.Elsewhere{known}, query, body) == IO.pure(Http.Reply,
    R.reply(Bool.pick(R.Said, known,
      R.Said{405, R.detail(Json.str("Method Not Allowed"))},
      R.Said{404, R.detail(Json.str("Not Found"))}))) : IO(Http.Reply)}
