# thalia-auth: a plugin of thalia's that asks for a bearer token (RFC 6750)
# before any route does. The program says which tokens are good; every request
# but those that it opens needs one. "GET /items" opens that method of the path,
# and HEAD with it; an entry without a method opens every method of its path.
#
#   T.serve_with([Auth.bearer(["GET /items"], token => is_good(token))], ...)
#
# `documented`, with the same list, has the OpenAPI document say so.
import Base
import ezhttp@0.57.0.0/src/http.bend as Http
import ezhttp@0.57.0.0/src/qs.bend as Qs
import ./src/openapi.bend as Openapi
import ./src/token.bend as Token

# --- what is refused ---

# the answer without a token that is good: 401, and `how` one is to be shown
# (RFC 6750 §3)
def refused(how: String) -> Http.Reply:
  Http.Reply{401, [Http.H{"www-authenticate", how},
    Http.H{"content-type", "application/json"}],
    "{\"detail\":\"Not authenticated\"}"}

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
def judged(good: Bool, answer: Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  match good:
    case True{}:
      answer(Unit{})
    case False{}:
      IO.pure(Http.Reply, refused("Bearer error=\"invalid_token\""))

# what answers, for a request that is open or a token that is good
def answered(
  open: Bool,
  shown: Maybe<&2, String>,
  is_good: String -> IO(Bool),
  answer: Unit -> IO(Http.Reply)
) -> IO(Http.Reply):
  match open shown:
    case True{} _:
      answer(Unit{})
    case False{} None{}:
      IO.pure(Http.Reply, refused("Bearer"))
    case False{} Some{token}:
      IO.bind(Bool, Http.Reply, is_good(token), good => judged(good, answer))

# the plugin: only a request with a token that `is_good` gets to the routes, or
# one that `open` opens: each entry is a path, "/health", or a method, a
# blank and a path, "GET /items"
def bearer(
  open: List<&2, String>,
  is_good: String -> IO(Bool)
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  +asked => answer =>
    answered(opened(open, asked), token(asked), is_good, answer)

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
  open: List<&2, String>,
  answer: Unit -> IO(Http.Reply)
) -> IO(Http.Reply):
  match document:
    case True{}:
      IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
        reply => IO.pure(Http.Reply, Openapi.shown(open, reply)))
    case False{}:
      answer(Unit{})

# the plugin that has /openapi.json say where a token is needed; give it the
# list that `bearer` is given. It asks for none: `bearer` does that
def documented(
  open: List<&2, String>
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  asked => answer => told(for_document(asked), open, answer)
