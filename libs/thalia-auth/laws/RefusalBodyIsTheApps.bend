# A program may give the 401 a body of its own, a JSON value: `bearer_with` or
# `bearer_for_with` sends it, and `documented_with` or `documented_for_with`,
# given the same value, has /openapi.json tell of it. The shape in the document
# is read off the body, so there is no second thing to keep in step. It says
# that an object has its members, each of its JSON type, all of them required,
# and of any other value its type. It says nothing further down.
#
# The body changes nothing else: the status is 401, `WWW-Authenticate` is what
# it was (RFC 6750 §3) and no refused request reaches the routes. The plugins
# that take no body are those that take `default_body`.
#
# Trusted, not proved: that ezjson writes a value as JSON.
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../main.bend as Auth
import ../src/openapi.bend as Openapi
import ./defs/Offered.bend as Offered

# --- the plugins there were ---

# LAW: `bearer` is `bearer_with` the plugin's own body
law bearer_default:
  for +open: List<&2, String>
  for is_good: String -> IO(Bool)
  {Auth.bearer(open, is_good)
    == Auth.bearer_with(Auth.default_body(), open, is_good)
    : Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply)}

# LAW: so is `bearer_for` of `bearer_for_with`
law bearer_for_default:
  for asked: Auth.Asked()
  for +open: List<&2, String>
  for pages: List<&2, String>
  for is_good: String -> IO(Bool)
  {Auth.bearer_for(asked, open, pages, is_good)
    == Auth.bearer_for_with(Auth.default_body(), asked, open, pages, is_good)
    : Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply)}

# LAW: `documented` tells of that body
law documented_default:
  for +open: List<&2, String>
  {Auth.documented(open) == Auth.documented_with(Auth.default_body(), open)
    : Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply)}

# LAW: as `documented_for` does
law documented_for_default:
  for asked: Auth.Asked()
  for +open: List<&2, String>
  {Auth.documented_for(asked, open)
    == Auth.documented_for_with(Auth.default_body(), asked, open)
    : Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply)}

# --- the reply ---

# LAW: whatever the body, the status and the headers are the same
law same_head:
  for text: String
  for how: String
  {Auth.refused_with(text, how) == Http.Reply{401,
    [Http.H{"www-authenticate", how},
      Http.H{"content-type", "application/json"}], text} : Http.Reply}

# LAW: a request that shows no token gets the program's body, and what answers
# it is never run
law none_refused:
  for +body: Value.Json
  for +open: List<&2, String>
  for is_good: String -> IO(Bool)
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for closed: {Auth.opened(open, asked) == False{} : Bool}
  for none: {Auth.token(asked) == None{} : Maybe<&2, String>}
  {Auth.bearer_with(body, open, is_good)(asked)(answer)
    == IO.pure(Http.Reply, Auth.refused_with(Json.print(body), "Bearer"))
    : IO(Http.Reply)}

# LAW: one with a token is judged, and refused with that body
law token_judged:
  for +body: Value.Json
  for +open: List<&2, String>
  for is_good: String -> IO(Bool)
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +token: String
  for closed: {Auth.opened(open, asked) == False{} : Bool}
  for shown: {Auth.token(asked) == Some{token} : Maybe<&2, String>}
  {Auth.bearer_with(body, open, is_good)(asked)(answer)
    == IO.bind(Bool, Http.Reply, is_good(token),
      good => Auth.judged(Json.print(body), good, answer)) : IO(Http.Reply)}

# LAW: a token that isn't good is refused without running what answers
law bad_refused:
  for text: String
  for answer: Unit -> IO(Http.Reply)
  {Auth.judged(text, False{}, answer) == IO.pure(Http.Reply,
    Auth.refused_with(text, "Bearer error=\"invalid_token\"")) : IO(Http.Reply)}

# LAW: by route too, a request that isn't open and shows none never gets there
law none_refused_for:
  for +body: Value.Json
  for asked: Auth.Asked()
  for +open: List<&2, String>
  for pages: List<&2, String>
  for is_good: String -> IO(Bool)
  for +request: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for closed: {Auth.free(asked, open, pages, request) == False{} : Bool}
  for none: {Auth.token(request) == None{} : Maybe<&2, String>}
  {Auth.bearer_for_with(body, asked, open, pages, is_good)(request)(answer)
    == IO.pure(Http.Reply, Auth.refused_with(Json.print(body), "Bearer"))
    : IO(Http.Reply)}

# --- the document ---

# LAW: of the document, the operations get the shape of the body that is sent
law document_told:
  for +body: Value.Json
  for +open: List<&2, String>
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +wanted: {Auth.for_document(asked) == True{} : Bool}
  {Auth.documented_with(body, open)(asked)(answer)
    == IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
      reply => IO.pure(Http.Reply, Openapi.shown(
        members => Openapi.paths(Openapi.schema_of(body), open, members),
        reply))) : IO(Http.Reply)}

# LAW: and by route
law document_told_for:
  for +body: Value.Json
  for asked: Auth.Asked()
  for +open: List<&2, String>
  for +request: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +wanted: {Auth.for_document(request) == True{} : Bool}
  {Auth.documented_for_with(body, asked, open)(request)(answer)
    == IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
      reply => IO.pure(Http.Reply, Openapi.shown(
        members => Openapi.by_route(Openapi.schema_of(body), asked, open,
          members), reply))) : IO(Http.Reply)}

# LAW: the 401 that is added has that shape as its JSON
law added_shape:
  for +shape: Value.Json
  {Offered.schema(Openapi.unauthorized(shape)) == Some{shape}
    : Maybe<&2, Value.Json>}
