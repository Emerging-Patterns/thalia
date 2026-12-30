# Which route a request is for, and what is answered.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.39.0.0/src/http.bend as Http
import ezhttp@0.39.0.0/src/qs.bend as Qs
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value
import ./declared.bend as Declared
import ./document.bend as D

# what a route is asked: the parts of the path that are inputs, the query and
# the body's octets
type Asked is Type:
  Asked{path: List<&2, Qs.Kv()>, query: List<&2, Qs.Kv()>, body: Bytes.Bytes}

# an answer before it is written
type Said is Data:
  Said{status: U32, body: Value.Json}

# a route: what is told of it, and what it does
type Route is Type:
  Route{doc: D.Doc, run: Asked -> IO(Said)}

# --- finding ---

# these pairs, when it is so
def given(cond: Bool, pairs: List<&2, Qs.Kv()>) -> Maybe<&2, List<&2, Qs.Kv()>>:
  match cond:
    case True{}:
      Some{pairs}
    case False{}:
      None{}

# what a part of a path gives for that of a route's: an input's value, which is
# never empty, or nothing when it is the same text; None when it doesn't fit
def part(
  slot: Bool,
  +want: String,
  +got: String
) -> Maybe<&2, List<&2, Qs.Kv()>>:
  match slot:
    case True{}:
      given(Bool.not(String.is_empty(got)), [(Declared.slot(want), got)])
    case False{}:
      given(String.eq(want, got), Nil{})

# both, when there are both
def both(
  one: Maybe<&2, List<&2, Qs.Kv()>>,
  two: Maybe<&2, List<&2, Qs.Kv()>>
) -> Maybe<&2, List<&2, Qs.Kv()>>:
  match one two:
    case Some{one} Some{two}:
      Some{List.append(&2, Qs.Kv(), one, two)}
    case _ _:
      None{}

# what the parts of a path are for a route's, None when it is not the route's
def slots(
  route: List<&2, String>,
  parts: List<&2, String>
) -> Maybe<&2, List<&2, Qs.Kv()>>:
  match route parts:
    case Nil{} Nil{}:
      Some{Nil{}}
    case Con{+want, route} Con{got, parts}:
      both(part(Declared.is_slot(want), want, got), slots(route, parts))
    case _ _:
      None{}

# a route that was found, or whether there is one of the path for another method
type Found is Type:
  Here{run: Asked -> IO(Said), path: List<&2, Qs.Kv()>}
  Elsewhere{other_method: Bool}

# what is found from this route on: this one when it has the path and the
# method, else what is found after it, knowing whether a path was seen
def found(
  slots: Maybe<&2, List<&2, Qs.Kv()>>,
  same: Bool,
  run: Asked -> IO(Said),
  rest: Bool -> Found,
  seen: Bool
) -> Found:
  match slots same:
    case Some{path} True{}:
      Here{run, path}
    case Some{_} False{}:
      rest(True{})
    case None{} _:
      rest(seen)

# the first route of this path and method, or whether there is one of the path
def find(
  routes: List<&1, Route>,
  +verb: String,
  +parts: List<&2, String>,
  seen: Bool
) -> Found:
  match routes:
    case Nil{}:
      Elsewhere{seen}
    case Con{Route{D.Doc{of, path, _, _, _, _, _}, run}, more}:
      found(slots(String.split(path, '/'), parts), String.eq(of, verb), run,
        seen => find(more, verb, parts, seen), seen)

# the parts of a path, each as it was before it was written into one
def parts(texts: List<&2, String>) -> List<&2, String>:
  match texts:
    case Nil{}:
      Nil{}
    case Con{txt, more}:
      Qs.unquote(txt) <> parts(more)

# --- answering ---

# what is told of the routes
def docs(routes: List<&1, Route>) -> List<&2, D.Doc>:
  match routes:
    case Nil{}:
      Nil{}
    case Con{Route{doc, _}, more}:
      doc <> docs(more)

# why there is no answer
def detail(why: Value.Json) -> Value.Json:
  Json.obj([("detail", why)])

# an answer as it is sent
def reply(said: Said) -> Http.Reply:
  Said{status, body} = said
  Http.Reply{status, [Http.H{"content-type", "application/json"}],
    Json.print(body)}

# an answer that needs no handler
def refuse(status: U32, why: String) -> IO(Http.Reply):
  IO.pure(Http.Reply, reply(Said{status, detail(Json.str(why))}))

# what the route that was found answers
def answer(
  found: Found,
  query: List<&2, Qs.Kv()>,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  match found:
    case Here{run, path}:
      IO.bind(Said, Http.Reply, run(Asked{path, query, body}),
        said => IO.pure(Http.Reply, reply(said)))
    case Elsewhere{True{}}:
      refuse(405, "Method Not Allowed")
    case Elsewhere{False{}}:
      refuse(404, "Not Found")

# HEAD is answered as GET; the server leaves the body out
def verb(+method: String) -> String:
  Bool.pick(String, String.eq(method, "HEAD"), "GET", method)

def serve.on(
  is_document: Bool,
  is_get: Bool,
  title: String,
  version: String,
  routes: List<&1, Route>,
  verb: String,
  +target: String,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  match is_document is_get:
    case True{} True{}:
      IO.pure(Http.Reply,
        reply(Said{200, D.document(title, version, docs(routes))}))
    case True{} False{}:
      refuse(405, "Method Not Allowed")
    case False{} _:
      answer(find(routes, verb,
          parts(String.split(Qs.target.path(target), '/')), False{}),
        Qs.parse(Qs.target.query(target)), body)

# what these routes, and the document of them at /openapi.json, answer to a
# request
def serve(
  title: String,
  version: String,
  routes: List<&1, Route>,
  method: String,
  +target: String,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  +verb = verb(method)
  serve.on(String.eq(Qs.target.path(target), "/openapi.json"),
    String.eq(verb, "GET"), title, version, routes, verb, target, body)
