# A cache must not give the reply to one origin's request to another's. Whether
# a reply has the headers of the protocol, and which, depends on the request's
# `Origin`, so every reply that isn't the same for all says `Vary: Origin`: the
# one to a request without an `Origin` and to one whose origin isn't allowed
# too, as a cache keeps those as well (Fetch, "CORS protocol and HTTP
# caches"). Only where every reply says `*` is it left out. Nothing else of a
# reply that gets no headers of the protocol changes, but that it loses any it
# had of them (laws/OneOfEachHeader.bend). A preflight is not covered: what
# answers OPTIONS isn't cached.
#
# also rests on: ezhttp's laws by `Cors` (which origins get which headers)
import Base
import ezhttp@0.54.0.0/src/cors.bend as Rules
import ezhttp@0.54.0.0/src/http.bend as Http
import ./defs/Owned.bend as Owned
import ../main.bend as Cors

# whether headers have `Vary: Origin`
def varies.in(headers: List<&2, Http.Header>) -> Bool:
  match headers:
    case Nil{}:
      False{}
    case Con{Http.H{name, value}, more}:
      Bool.or(Bool.and(String.eq(name, "Vary"), String.eq(value, "Origin")),
        varies.in(more))

# whether a reply has `Vary: Origin`; a torn one is never sent as it is
def varies(reply: Http.Reply) -> Bool:
  match reply:
    case Http.Torn{_}:
      True{}
    case Http.Reply{_, headers, _}:
      varies.in(headers)

# LAW: unless the request's origin is answered `*`, the reply says that it
# varies by it
law shared_vary:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +verb: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +sent: String
  for +reply: Http.Reply
  for +shared: {String.eq(Rules.cors.acao(origins,
    Bool.and(credentials, Bool.not(Rules.cors.star(origins))),
    Http.headers.find(headers, "origin")), "*") == False{} : Bool}
  {varies(Cors.replied(
      Rules.Cfg{origins, methods, allowed, credentials, max_age, expose},
      Http.Request{verb, target, headers, sent}, reply)) == True{} : Bool}

# LAW: a reply to an origin that gets no headers is as it was, but for `Vary`
# and the headers of the protocol it had
law refused_only_vary:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +verb: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +sent: String
  for +status: U32
  for +had: List<&2, Http.Header>
  for +body: String
  for +none: {String.is_empty(Rules.cors.acao(origins,
    Bool.and(credentials, Bool.not(Rules.cors.star(origins))),
    Http.headers.find(headers, "origin"))) == True{} : Bool}
  {Cors.replied(
      Rules.Cfg{origins, methods, allowed, credentials, max_age, expose},
      Http.Request{verb, target, headers, sent},
      Http.Reply{status, had, body})
    == Http.Reply{status, Http.H{"Vary", "Origin"} <> Owned.others(had), body}
    : Http.Reply}
