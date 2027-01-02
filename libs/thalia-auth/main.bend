# thalia-auth: asks for a bearer token before any route of a thalia API answers.
#
# A plugin of thalia's, by RFC 6750. The program says which tokens are good;
# every request but those that it opens needs one. "GET /items" opens that
# method of the path, and HEAD with it; an entry without a method opens every
# method of its path.
#
#   T.serve_with([Auth.bearer(["GET /items"], token => is_good(token))], ...)
#
# `documented`, with the same list, has the OpenAPI document say so.
#
# `bearer_with` and `documented_with` take a body of the program's own for the
# 401, the same JSON value for both.
#
# `bearer_for` opens routes by their ids instead, asking thalia which route a
# request is for, with `documented_for` for the document:
#
#   T.serve_with([Auth.bearer_for(T.asked(routes()), ["show_item"],
#     ["/openapi.json"], token => is_good(token))], ...)
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./src/openapi.bend as Openapi
import ./src/token.bend as Token

# --- what is refused ---

# the body of a refusal, unless the program says another
def default_body() -> Value.Json:
  Json.obj([("detail", Json.str("Not authenticated"))])

# `default_body` as it is sent, written out so that no request prints it
def default_text() -> String:
  "{\"detail\":\"Not authenticated\"}"

# the answer without a token that is good: 401, how one is to be shown (RFC
# 6750 §3), and this text of JSON
def refused_with(text: String, how: String) -> Http.Reply:
  Http.Reply{401, [Http.H{"www-authenticate", how},
    Http.H{"content-type", "application/json"}], text}

# that answer with the plugin's own body
def refused(how: String) -> Http.Reply:
  refused_with(default_text(), how)

# --- what goes on ---

# the token of a request, None unless it shows exactly one
def token(asked: Http.Request) -> Maybe<&2, String>:
  match asked:
    case Http.Bad{_}:
      None{}
    case Http.Request{_, _, headers, _}:
      Token.shown(headers)

# whether a request is one that an entry opens, its path letter for letter as
# it was sent
def opened(open: List<&2, String>, asked: Http.Request) -> Bool:
  match asked:
    case Http.Bad{_}:
      False{}
    case Http.Request{method, target, _, _}:
      Openapi.opens(open, method, Qs.target.path(target))

# what answers, when the token is good
def judged(text: String, good: Bool, answer: Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  match good:
    case True{}:
      answer(Unit{})
    case False{}:
      IO.pure(Http.Reply, refused_with(text,
        "Bearer error=\"invalid_token\""))

# what answers, for a request that is open or a token that is good
def answered(
  text: String,
  open: Bool,
  shown: Maybe<&2, String>,
  is_good: String -> IO(Bool),
  answer: Unit -> IO(Http.Reply)
) -> IO(Http.Reply):
  match open shown:
    case True{} _:
      answer(Unit{})
    case False{} None{}:
      IO.pure(Http.Reply, refused_with(text, "Bearer"))
    case False{} Some{token}:
      IO.bind(Bool, Http.Reply, is_good(token), good => judged(text, good, answer))

# the plugin that refuses with this text of JSON
def guarded(
  +text: String,
  open: List<&2, String>,
  is_good: String -> IO(Bool)
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  +asked => answer =>
    answered(text, opened(open, asked), token(asked), is_good, answer)

# the plugin: only a request with a token that `is_good` gets to the routes, or
# one that `open` opens: each entry is a path, "/health", or a method, a
# blank and a path, "GET /items"
def bearer(
  open: List<&2, String>,
  is_good: String -> IO(Bool)
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  guarded(default_text(), open, is_good)

# `bearer` with a body of the program's own in its 401; give the same one to
# `documented_with`
def bearer_with(
  body: Value.Json,
  open: List<&2, String>,
  is_good: String -> IO(Bool)
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  guarded(Json.print(body), open, is_good)

# --- what is open by route ---

# which route each of some requests is for: thalia's `T.asked(routes())`. It
# says an id, "" for a route that has none of its own, or None where no route
# answers
def Asked() -> Type:
  List<&2, Openapi.Line()> -> List<&2, Maybe<&2, String>>

# whether a request is for one of the pages: read, and its path one of them,
# letter for letter as it was sent
def paged(pages: List<&2, String>, +method: String, +path: String) -> Bool:
  Bool.and(Bool.or(String.eq(method, "GET"), String.eq(method, "HEAD")),
    Bool.and(Openapi.among(path, pages), String.starts_with(path, "/")))

# whether a request is open, given what was said of its route: by the route's
# id, and where no route answers by its page
def free.by(
  said: List<&2, Maybe<&2, String>>,
  open: List<&2, String>,
  pages: List<&2, String>,
  method: String,
  path: String
) -> Bool:
  match said:
    case Nil{}:
      False{}
    case Con{None{}, _}:
      paged(pages, method, path)
    case Con{Some{id}, _}:
      Openapi.listed(open, Some{id})

# whether a request is open
def free(
  asked: Asked(),
  open: List<&2, String>,
  pages: List<&2, String>,
  request: Http.Request
) -> Bool:
  match request:
    case Http.Bad{_}:
      False{}
    case Http.Request{+method, +target, _, _}:
      free.by(asked([(method, target)]), open, pages, method,
        Qs.target.path(target))

# the plugin that opens routes by their ids and refuses with this text of JSON
def guarded_for(
  +text: String,
  asked: Asked(),
  open: List<&2, String>,
  pages: List<&2, String>,
  is_good: String -> IO(Bool)
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  +request => answer =>
    answered(text, free(asked, open, pages, request), token(request), is_good,
      answer)

# the plugin that opens routes by their ids: only a request with a token that
# `is_good` gets to the routes, or one for a route whose id is in `open`.
# `pages` are the paths that no route answers and that are read without one,
# as "/openapi.json"
def bearer_for(
  asked: Asked(),
  open: List<&2, String>,
  pages: List<&2, String>,
  is_good: String -> IO(Bool)
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  guarded_for(default_text(), asked, open, pages, is_good)

# `bearer_for` with a body of the program's own in its 401; give the same one
# to `documented_for_with`
def bearer_for_with(
  body: Value.Json,
  asked: Asked(),
  open: List<&2, String>,
  pages: List<&2, String>,
  is_good: String -> IO(Bool)
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  guarded_for(Json.print(body), asked, open, pages, is_good)

# --- what the document says ---

# whether a request is for the OpenAPI document
def for_document(asked: Http.Request) -> Bool:
  match asked:
    case Http.Bad{_}:
      False{}
    case Http.Request{_, target, _, _}:
      String.eq(Qs.target.path(target), "/openapi.json")

# the reply to such a request is told of the token; any other is left alone
def told(
  document: Bool,
  walk: Openapi.Walk(),
  answer: Unit -> IO(Http.Reply)
) -> IO(Http.Reply):
  match document:
    case True{}:
      IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
        reply => IO.pure(Http.Reply, Openapi.shown(walk, reply)))
    case False{}:
      answer(Unit{})

# the plugin that has /openapi.json say where a token is needed, and that the
# 401 has a body of this shape
def telling(
  +shape: Value.Json,
  open: List<&2, String>
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  asked => answer => told(for_document(asked),
    members => Openapi.paths(shape, open, members), answer)

# the plugin that has /openapi.json say where a token is needed; give it the
# list that `bearer` is given. It asks for none: `bearer` does that
def documented(
  open: List<&2, String>
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  telling(Openapi.refusal(), open)

# `documented` for `bearer_with`: give it what that is given
def documented_with(
  body: Value.Json,
  open: List<&2, String>
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  telling(Openapi.schema_of(body), open)

# `telling` for the routes that are opened by id
def telling_for(
  +shape: Value.Json,
  asked: Asked(),
  open: List<&2, String>
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  request => answer => told(for_document(request),
    members => Openapi.by_route(shape, asked, open, members), answer)

# `documented` for `bearer_for`: give it what that is given
def documented_for(
  asked: Asked(),
  open: List<&2, String>
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  telling_for(Openapi.refusal(), asked, open)

# `documented_for` for `bearer_for_with`: give it what that is given
def documented_for_with(
  body: Value.Json,
  asked: Asked(),
  open: List<&2, String>
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  telling_for(Openapi.schema_of(body), asked, open)
