# Which route a request is for, and what is answered.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x378b2040883422522511f5be27114c6b/src/shape.bend as S
import 0x378b2040883422522511f5be27114c6b/src/declared.bend as Shapes
import ./declared.bend as Declared
import ./document.bend as D
import ./headers.bend as Headers
import ./input.bend as I

# what a route is asked: the parts of the path that are inputs, the query,
# the headers and the body's octets
type Asked is Type:
  Asked{path: List<&2, Qs.Kv()>, query: List<&2, Qs.Kv()>,
    headers: List<&2, Http.Header>, body: Bytes.Bytes}

# an answer before it is written, and one with headers of its handler's. A
# refusal, a handler's or one of thalia's own, is marked as one where it is
# made, by its reason: `Turned` is a handler's with room for headers
type Said is Data:
  Said{status: U32, body: Value.Json}
  Headed{headers: List<&2, Headers.Field()>, status: U32, body: Value.Json}
  Refused{status: U32, why: Value.Json}
  Turned{headers: List<&2, Headers.Field()>, status: U32, why: Value.Json}

# how a route is declared: right, or wrong, with the reason
type Declaration is Data:
  Sound{}
  RouteDeclaredWrong{why: String}
  RefusalsDeclaredWrong{why: String}
  HeadersDeclaredWrong{why: String}

# what is told of a route but for its method and path
type About is Data:
  About{id: String, says: String, inputs: List<&2, I.Input>, status: U32,
    answer: S.Shape, refused: List<&2, Declared.Refusal()>,
    sends: List<&2, Declared.Sent()>, tag: String}

# a route's method and path, and `more`: the rest of what is told of it, and
# what it does.
#
# `more` is made only for who calls it. A request for another route never does,
# so of the routes passed by there is little to build and to free: a server
# makes all of them for every request.
#
# `Never` is of nothing, as nothing is Empty. It is there for the compiler: a
# type that holds itself is kept behind one word, another has each of its parts
# kept apart, and a function, a list of routes too, can't be built with more
# than 247 words at hand. Without it a list of about 30 routes didn't build
#
# Its type says how it is declared, so that only the compiler has to look: what
# is served is a `Route<Sound{}>`, and nothing is looked at while it is.
#
# A `Group` stands for the routes it holds, under one name in the document. It
# is one value, so naming routes costs a request nothing for each of them
type Route<-declared: Declaration> is Type:
  Route{verb: String, path: String,
    more: Unit -> About & (Asked -> IO(Said))}
  Group{tag: String, routes: List<&1, Route<Sound{}>>}
  Never{gone: Empty, of: Route<declared>}

# the route that is told of as this and does this
def made(
  -declared: Declaration,
  doc: D.Doc,
  run: Asked -> IO(Said)
) -> Route<declared>:
  match doc:
    case D.Doc{verb, path, id, says, inputs, status, answer, refused, sends, tag}:
      Route{verb, path, _u => (About{id, says, inputs, status, answer, refused,
        sends, tag}, run)}

# what a route does
def does(got: About & (Asked -> IO(Said))) -> Asked -> IO(Said):
  (_, run) = got
  run

# what is told of a route of this method and path
def whole(
  verb: String,
  path: String,
  got: About & (Asked -> IO(Said))
) -> D.Doc:
  (about, _) = got
  match about:
    case About{id, says, inputs, status, answer, refused, sends, tag}:
      D.Doc{verb, path, id, says, inputs, status, answer, refused, sends, tag}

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

# --- a route that can't be it ---
#
# Splitting a route's path makes a list, and most routes a request is held
# against aren't the one it asks. So a path is first walked along the parts of
# the request, which makes nothing, and it is split only when that doesn't
# already tell that it is another's (proofs/lemmas/Near.bend).

# whether a path's next character is this one
def starts(path: String, char: Char) -> Bool:
  match path:
    case SNil{}:
      False{}
    case SCon{first, _}:
      Char.is_eq(first, char)

# whether a route's path may still have these parts: `left` of one of them and
# the parts after it. `so_far` is whether it has what came before, `skip`
# whether this is a part that starts with a `{`, and `slash` whether its next
# character is a `/`. Such a part may be an input, which any text is for, so it
# is taken to fit: the walk goes on at the path's next `/`
def near(
  path: String,
  so_far: Bool,
  skip: Bool,
  slash: Bool,
  left: String,
  more: List<&2, String>
) -> Bool:
  match path so_far skip slash left more:
    case _ False{} _ _ _ _:
      False{}
    case SNil{} True{} True{} _ _ Nil{}:
      True{}
    case SNil{} True{} False{} _ SNil{} Nil{}:
      True{}
    case SCon{_, +rest} True{} True{} True{} _ Con{part, others}:
      near(rest, True{}, starts(rest, '{'), starts(rest, '/'), part, others)
    case SCon{_, +rest} True{} False{} True{} SNil{} Con{part, others}:
      near(rest, True{}, starts(rest, '{'), starts(rest, '/'), part, others)
    case SCon{_, +rest} True{} True{} False{} left others:
      near(rest, True{}, True{}, starts(rest, '/'), left, others)
    case SCon{char, +rest} True{} False{} False{} SCon{got, left} others:
      near(rest, Char.is_eq(char, got), False{}, starts(rest, '/'), left, others)
    case _ True{} _ _ _ _:
      False{}

# `slots` of a path's parts, unless the walk already told there are none
def matched.on(
  may: Bool,
  path: String,
  parts: List<&2, String>
) -> Maybe<&2, List<&2, Qs.Kv()>>:
  match may:
    case True{}:
      slots(String.split(path, '/'), parts)
    case False{}:
      None{}

# what the parts of a request's path are for a route's path: `slots` of its
# parts
def matched(
  +path: String,
  +parts: List<&2, String>
) -> Maybe<&2, List<&2, Qs.Kv()>>:
  match parts:
    case Nil{}:
      slots(String.split(path, '/'), Nil{})
    case Con{part, more}:
      matched.on(near(path, True{}, starts(path, '{'), starts(path, '/'), part,
        more), path, parts)

# a route that was found, or the methods of those that have the path
type Found is Type:
  Here{run: Asked -> IO(Said), path: List<&2, Qs.Kv()>}
  Elsewhere{verbs: List<&2, String>}

# what is found from this route on: this one when it has the path and the
# method, else what is found after it, knowing the methods the path was seen with
def found(
  slots: Maybe<&2, List<&2, Qs.Kv()>>,
  same: Bool,
  verb: String,
  more: Unit -> About & (Asked -> IO(Said)),
  rest: List<&2, String> -> Found,
  seen: List<&2, String>
) -> Found:
  match slots same:
    case Some{path} True{}:
      Here{does(more(Unit{})), path}
    case Some{_} False{}:
      rest(verb <> seen)
    case None{} _:
      rest(seen)

# the first route of this path and method, else what `next` finds, knowing the
# methods the path was seen with. A group's routes come before those after it
def find.then(
  routes: List<&1, Route<Sound{}>>,
  +verb: String,
  +parts: List<&2, String>,
  seen: List<&2, String>,
  next: List<&2, String> -> Found
) -> Found:
  match routes:
    case Nil{}:
      next(seen)
    case Con{Route{+of, path, about}, more}:
      found(matched(path, parts), String.eq(of, verb), of, about,
        seen => find.then(more, verb, parts, seen, next), seen)
    case Con{Group{_, routes}, more}:
      find.then(routes, verb, parts, seen,
        seen => find.then(more, verb, parts, seen, next))
    case Con{Never{gone, _}, _}:
      match gone:

# the first route of this path and method, or the methods of those of the path
def find(
  routes: List<&1, Route<Sound{}>>,
  verb: String,
  parts: List<&2, String>,
  seen: List<&2, String>
) -> Found:
  find.then(routes, verb, parts, seen, seen => Elsewhere{seen})

# the parts of a path, each as it was before it was written into one
def parts(texts: List<&2, String>) -> List<&2, String>:
  match texts:
    case Nil{}:
      Nil{}
    case Con{txt, more}:
      Qs.unquote(txt) <> parts(more)

# --- answering ---

# what is told of the routes
def docs(routes: List<&1, Route<Sound{}>>) -> List<&2, D.Doc>:
  match routes:
    case Nil{}:
      Nil{}
    case Con{Route{verb, path, about}, more}:
      whole(verb, path, about(Unit{})) <> docs(more)
    case Con{Group{tag, routes}, more}:
      List.append(&2, D.Doc, D.tagging(tag, docs(routes)), docs(more))
    case Con{Never{gone, _}, _}:
      match gone:

# why there is no answer
def detail(why: Value.Json) -> Value.Json:
  Json.obj([("detail", why)])

# an answer as it is sent, once it is known whether its status has a body and
# whether a reply can end with it
def written(
  bare: Bool,
  is_one: Bool,
  status: U32,
  body: Value.Json
) -> Http.Reply:
  match bare is_one:
    case True{} _:
      Http.Reply{status, [], ""}
    case False{} True{}:
      Http.Reply{status, [Http.H{"content-type", "application/json"}],
        Json.print(body)}
    case False{} False{}:
      Http.Reply{500, [Http.H{"content-type", "application/json"}],
        Json.print(body)}

# a reply with its handler's headers after its own. One that can't be sent
# makes the answer a 500 with none of them, and so does a status that is none,
# which is a 500 already
def adorned(
  sound: Bool,
  sent: Bool,
  headers: List<&2, Headers.Field()>,
  reply: Http.Reply
) -> Http.Reply:
  match sound sent reply:
    case False{} _ _:
      Http.Reply{500, [Http.H{"content-type", "application/json"}],
        Json.print(detail(Json.str("A header of the answer can't be sent")))}
    case True{} True{} Http.Reply{status, own, body}:
      Http.Reply{status, List.append(&2, Http.Header, own,
        Headers.written(headers)), body}
    case True{} _ reply:
      reply

# an answer with its handler's headers as it is sent
def headed(
  +headers: List<&2, Headers.Field()>,
  +status: U32,
  body: Value.Json
) -> Http.Reply:
  adorned(Headers.sound(headers), Declared.is_status(status), headers,
    written(Declared.bodiless(status), Declared.is_status(status), status,
      body))

# an answer as it is sent
def reply(said: Said) -> Http.Reply:
  match said:
    case Said{+status, body}:
      written(Declared.bodiless(status), Declared.is_status(status), status,
        body)
    case Headed{headers, status, body}:
      headed(headers, status, body)
    case Refused{+status, why}:
      written(Declared.bodiless(status), Declared.is_status(status), status,
        detail(why))
    case Turned{headers, status, why}:
      headed(headers, status, detail(why))

# each of these texts once
def once(texts: List<&2, String>) -> List<&2, String>:
  match texts:
    case Nil{}:
      Nil{}
    case Con{+txt, +more}:
      I.with(String, Bool.not(Shapes.has(txt, more)), txt, once(more))

# the methods a path may be asked with, when its routes have these: HEAD is
# answered as GET
def allowed(+verbs: List<&2, String>) -> List<&2, String>:
  once(I.with(String, Shapes.has("GET", verbs), "HEAD", verbs))

# a reply that names the methods its path is for, before its other headers
def allowing(verbs: List<&2, String>, reply: Http.Reply) -> Http.Reply:
  match reply:
    case Http.Reply{status, headers, body}:
      Http.Reply{status,
        Http.H{"allow", String.join(allowed(verbs), ", ")} <> headers, body}
    case Http.Torn{why}:
      Http.Torn{why}

# why a path isn't answered for a method, and the methods that it is for
def not_allowed(verbs: List<&2, String>) -> Http.Reply:
  allowing(verbs, reply(Refused{405, Json.str("Method Not Allowed")}))

# what the route that was found answers, each answer written by `render`
def answer.by(
  render: Said -> Http.Reply,
  found: Found,
  query: List<&2, Qs.Kv()>,
  headers: List<&2, Http.Header>,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  match found:
    case Here{run, path}:
      IO.bind(Said, Http.Reply, run(Asked{path, query, headers, body}),
        said => IO.pure(Http.Reply, render(said)))
    case Elsewhere{Nil{}}:
      IO.pure(Http.Reply, render(Refused{404, Json.str("Not Found")}))
    case Elsewhere{+verbs}:
      IO.pure(Http.Reply, allowing(verbs,
        render(Refused{405, Json.str("Method Not Allowed")})))

# what the route that was found answers
def answer(
  found: Found,
  query: List<&2, Qs.Kv()>,
  headers: List<&2, Http.Header>,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  answer.by(said => reply(said), found, query, headers, body)

# HEAD is answered as GET; the server leaves the body out
def verb(+method: String) -> String:
  Bool.pick(String, String.eq(method, "HEAD"), "GET", method)

# --- which route a request is for ---
#
# For whoever has to know it before the route is asked, as a plugin that lets
# some routes be asked without a token. It reads what is told of the routes, of
# which there can be any number of readers, and picks as `find` does: a route
# with the path and the method, the first one listed
# (laws/AskedRouteIsTheOneThatAnswers.bend).

# what is told of each route, those of a group in the group's place, before
# these: the order `find.then` looks in
def told(
  routes: List<&1, Route<Sound{}>>,
  rest: List<&2, D.Doc>
) -> List<&2, D.Doc>:
  match routes:
    case Nil{}:
      rest
    case Con{Route{verb, path, about}, more}:
      whole(verb, path, about(Unit{})) <> told(more, rest)
    case Con{Group{_, inner}, more}:
      told(inner, told(more, rest))
    case Con{Never{gone, _}, _}:
      match gone:

# the name of this one when it has the path and the method, else what is found
# after it
def chosen.at(
  slots: Maybe<&2, List<&2, Qs.Kv()>>,
  same: Bool,
  id: String,
  rest: Unit -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match slots same:
    case Some{_} True{}:
      Some{id}
    case _ _:
      rest(Unit{})

# the name of the first route of this path and method, None when there is none
def chosen(
  docs: List<&2, D.Doc>,
  +verb: String,
  +parts: List<&2, String>
) -> Maybe<&2, String>:
  match docs:
    case Nil{}:
      None{}
    case Con{D.Doc{of, path, id, _, _, _, _, _, _, _}, more}:
      chosen.at(matched(path, parts), String.eq(of, verb), id,
        _u => chosen(more, verb, parts))

# whether a route has this name
def named(+id: String, docs: List<&2, D.Doc>) -> Bool:
  match docs:
    case Nil{}:
      False{}
    case Con{D.Doc{_, _, one, _, _, _, _, _, _, _}, more}:
      Bool.or(String.eq(one, id), named(id, more))

# whether another route after this one has its name, when this is the first
# that has it; else what is said of the routes after
def shared.at(
  hit: Bool,
  id: String,
  more: List<&2, D.Doc>,
  rest: Unit -> Bool
) -> Bool:
  match hit:
    case True{}:
      named(id, more)
    case False{}:
      rest(Unit{})

# whether two routes have it, the list walked once
def shared(+id: String, docs: List<&2, D.Doc>) -> Bool:
  match docs:
    case Nil{}:
      False{}
    case Con{D.Doc{_, _, one, _, _, _, _, _, _, _}, +more}:
      shared.at(String.eq(one, id), id, more, _u => shared(id, more))

# a route's name as it is given: "" when another route has it too, so that
# what is said of one is not taken to be said of the other
def own(
  docs: List<&2, D.Doc>,
  found: Maybe<&2, String>
) -> Maybe<&2, String>:
  match found:
    case None{}:
      None{}
    case Some{+id}:
      Some{Bool.pick(String, shared(id, docs), "", id)}

# the name of the route that a request is for. There is none where the document
# is served, which no route answers
def asked.on(
  is_document: Bool,
  +docs: List<&2, D.Doc>,
  method: String,
  target: String
) -> Maybe<&2, String>:
  match is_document:
    case True{}:
      None{}
    case False{}:
      own(docs, chosen(docs, verb(method),
        parts(String.split(Qs.target.path(target), '/'))))

# that of a request of this method and target
def asked(
  docs: List<&2, D.Doc>,
  method: String,
  +target: String
) -> Maybe<&2, String>:
  asked.on(String.eq(Qs.target.path(target), "/openapi.json"), docs, method,
    target)

# a request's method and target, as data that may be read more than once
def Line() -> Data:
  Sigma<&2, &2, String, _ => String>

# that of each of these, in their order
def asked.each(
  +docs: List<&2, D.Doc>,
  requests: List<&2, Line()>
) -> List<&2, Maybe<&2, String>>:
  match requests:
    case Nil{}:
      Nil{}
    case Con{(method, target), more}:
      asked(docs, method, target) <> asked.each(docs, more)

# the document, which `told` makes of what is told of the routes, or what the
# route that is found answers, each answer written by `render`
def serve.on(
  is_document: Bool,
  is_get: Bool,
  render: Said -> Http.Reply,
  told: List<&2, D.Doc> -> Value.Json,
  routes: List<&1, Route<Sound{}>>,
  verb: String,
  +target: String,
  rest: List<&2, Http.Header> & Bytes.Bytes
) -> IO(Http.Reply):
  match is_document is_get:
    case True{} True{}:
      IO.pure(Http.Reply, render(Said{200, told(docs(routes))}))
    case True{} False{}:
      IO.pure(Http.Reply, allowing(["GET"],
        render(Refused{405, Json.str("Method Not Allowed")})))
    case False{} _:
      (headers, body) = rest
      answer.by(render, find(routes, verb,
          parts(String.split(Qs.target.path(target), '/')), Nil{}),
        Qs.parse(Qs.target.query(target)), headers, body)

# `serve`, with what makes the document and what writes an answer
def serve.by(
  render: Said -> Http.Reply,
  told: List<&2, D.Doc> -> Value.Json,
  routes: List<&1, Route<Sound{}>>,
  method: String,
  +target: String,
  headers: List<&2, Http.Header>,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  +verb = verb(method)
  serve.on(String.eq(Qs.target.path(target), "/openapi.json"),
    String.eq(verb, "GET"), render, told, routes, verb, target, (headers, body))

# what these routes, and the document of them at /openapi.json, answer to a
# request
def serve(
  title: String,
  version: String,
  routes: List<&1, Route<Sound{}>>,
  method: String,
  target: String,
  headers: List<&2, Http.Header>,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  serve.by(said => reply(said), docs => D.document(title, version, docs),
    routes, method, target, headers, body)
