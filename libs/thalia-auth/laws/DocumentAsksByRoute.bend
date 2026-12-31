# With `documented_for`, /openapi.json says of each operation what `bearer_for`
# does with a request for it: it takes the operations' methods, in capitals,
# and paths, asks `asked` which route each is, in one call, and says that a
# token is needed on every one that isn't for a listed route, by the rule that
# the plugin goes by. The rest of the document is told as `documented` tells it
# (DocumentAsksForTheToken). The pages aren't operations of the document.
#
# What it says of a path with inputs, such as `/users/{id}`, it says of the
# route that such a request goes to. A value of an input that makes the path
# that of a route listed before it goes to that one, which the document tells
# of under its own path.
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../main.bend as Auth
import ../src/openapi.bend as Openapi
import ./defs/Names.bend as Names

# LAW: the plugin and the document go by one rule: what is said of a route is
# what decides
law one_rule:
  for +open: List<&2, String>
  for pages: List<&2, String>
  for method: String
  for path: String
  for +id: String
  for rest: List<&2, Maybe<&2, String>>
  {Auth.free.by(Some{id} <> rest, open, pages, method, path)
    == Openapi.listed(open, Some{id}) : Bool}

# LAW: an operation is open when its route is listed
law freed_listed:
  for +open: List<&2, String>
  for +line: Openapi.Line()
  for +lines: List<&2, Openapi.Line()>
  for +id: Maybe<&2, String>
  for +ids: List<&2, Maybe<&2, String>>
  for +listed: {Openapi.listed(open, id) == True{} : Bool}
  {Openapi.freed(open, line <> lines, id <> ids)
    == line <> Openapi.freed(open, lines, ids) : List<&2, Openapi.Line()>}

# LAW: and not when it isn't
law freed_unlisted:
  for +open: List<&2, String>
  for +line: Openapi.Line()
  for +lines: List<&2, Openapi.Line()>
  for +id: Maybe<&2, String>
  for +ids: List<&2, Maybe<&2, String>>
  for +unlisted: {Openapi.listed(open, id) == False{} : Bool}
  {Openapi.freed(open, line <> lines, id <> ids)
    == Openapi.freed(open, lines, ids) : List<&2, Openapi.Line()>}

# LAW: nor is one that no id is given for
law freed_unsaid:
  for open: List<&2, String>
  for +lines: List<&2, Openapi.Line()>
  {Openapi.freed(open, lines, []) == [] : List<&2, Openapi.Line()>}

# LAW: a member of a path item that is an operation is asked about
law operation_asked:
  for +path: String
  for +name: String
  for value: Value.Json
  for +more: List<&2, Value.Member()>
  for +rest: List<&2, Openapi.Line()>
  for +method: {Openapi.among(name, Openapi.methods()) == True{} : Bool}
  {Openapi.operations.of(path, (name, value) <> more, rest)
    == (String.to_upper(name), path) <> Openapi.operations.of(path, more, rest)
    : List<&2, Openapi.Line()>}

# LAW: every path's are
law path_asked:
  for +path: String
  for +value: Value.Json
  for +more: List<&2, Value.Member()>
  {Openapi.operations((path, value) <> more)
    == Openapi.operations.at(path, value, Openapi.operations(more))
    : List<&2, Openapi.Line()>}

# LAW: an operation that isn't among the open ones needs the token
law closed_secured:
  for +shape: Value.Json
  for +free: List<&2, Openapi.Line()>
  for +path: String
  for +name: String
  for value: Value.Json
  for +more: List<&2, Value.Member()>
  for +method: {Openapi.among(name, Openapi.methods()) == True{} : Bool}
  for +closed: {Openapi.among_lines(String.to_upper(name), path, free)
    == False{} : Bool}
  {Openapi.route.members(shape, free, path, (name, value) <> more)
    == (name, Openapi.operation(shape, value))
      <> Openapi.route.members(shape, free, path, more) : List<&2, Value.Member()>}

# LAW: one that is, is as it was
law open_kept:
  for +shape: Value.Json
  for +free: List<&2, Openapi.Line()>
  for +path: String
  for +name: String
  for value: Value.Json
  for +more: List<&2, Value.Member()>
  for +there: {Openapi.among_lines(String.to_upper(name), path, free)
    == True{} : Bool}
  {Openapi.route.members(shape, free, path, (name, value) <> more)
    == (name, value) <> Openapi.route.members(shape, free, path, more)
    : List<&2, Value.Member()>}

# LAW: what is no operation is as it was
law other_kept:
  for +shape: Value.Json
  for +free: List<&2, Openapi.Line()>
  for +path: String
  for +name: String
  for value: Value.Json
  for +more: List<&2, Value.Member()>
  for +other: {Openapi.among(name, Openapi.methods()) == False{} : Bool}
  {Openapi.route.members(shape, free, path, (name, value) <> more)
    == (name, value) <> Openapi.route.members(shape, free, path, more)
    : List<&2, Value.Member()>}

# LAW: each path's item is judged so
law path_judged:
  for +shape: Value.Json
  for +free: List<&2, Openapi.Line()>
  for +path: String
  for +value: Value.Json
  for +more: List<&2, Value.Member()>
  {Openapi.routes(shape, free, (path, value) <> more)
    == (path, Openapi.route.item(shape, free, path, value))
      <> Openapi.routes(shape, free, more) : List<&2, Value.Member()>}

# LAW: and its members
law item_judged:
  for +shape: Value.Json
  for +free: List<&2, Openapi.Line()>
  for +path: String
  for +pairs: Value.Json
  {Openapi.route.item(shape, free, path, Value.JObj{pairs})
    == Openapi.object(Openapi.route.members(shape, free, path,
      Json.members(Value.JObj{pairs}))) : Value.Json}

# LAW: every path stays, under its name and in its place
law routes_stay:
  for +shape: Value.Json
  for +free: List<&2, Openapi.Line()>
  for +members: List<&2, Value.Member()>
  {Names.of(Openapi.routes(shape, free, members)) == Names.of(members)
    : List<&2, String>}

# LAW: so does every member of a path item
law members_stay:
  for +shape: Value.Json
  for +free: List<&2, Openapi.Line()>
  for +path: String
  for +members: List<&2, Value.Member()>
  {Names.of(Openapi.route.members(shape, free, path, members)) == Names.of(members)
    : List<&2, String>}

# LAW: the paths are judged by what `asked` says of their operations
law by_asking:
  for +shape: Value.Json
  for asked: Auth.Asked()
  for +open: List<&2, String>
  for +members: List<&2, Value.Member()>
  {Openapi.by_route(shape, asked, open, members)
    == Openapi.routes(shape, Openapi.freed(open, Openapi.operations(members),
      asked(Openapi.operations(members))), members) : List<&2, Value.Member()>}

# LAW: a request for the document gets it judged so
law document_by_route:
  for asked: Auth.Asked()
  for +open: List<&2, String>
  for +request: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +wanted: {Auth.for_document(request) == True{} : Bool}
  {Auth.documented_for(asked, open)(request)(answer)
    == IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
      reply => IO.pure(Http.Reply, Openapi.shown(
        members => Openapi.by_route(Openapi.refusal(), asked, open, members), reply)))
    : IO(Http.Reply)}

# LAW: any other request is answered as it would be without the plugin
law other_by_route:
  for asked: Auth.Asked()
  for +open: List<&2, String>
  for +request: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +other: {Auth.for_document(request) == False{} : Bool}
  {Auth.documented_for(asked, open)(request)(answer) == answer(Unit{})
    : IO(Http.Reply)}
