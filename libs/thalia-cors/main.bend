# thalia-cors: lets pages of other origins ask a thalia API, by CORS.
#
# A plugin of thalia's, by the Fetch standard's CORS protocol (ezhttp's
# src/cors.bend has the rules).
#
#   T.serve_with([Cors.plugin(Cors.allow(["https://app.example"]))], ...)
#
# and, for the replies ezhttp's server writes itself, `~Cors.adorn(cfg)` to
# http.serve_forever_octets_adorned
import Base
import ezhttp@0.62.0.0/src/cors.bend as Rules
import ezhttp@0.62.0.0/src/http.bend as Http

# who may ask, with what, and what they may read. With `*` among the origins,
# `credentials` counts as `False{}`
def Cfg() -> Data:  # noqa: L001 re-export of the type Rules.Cfg
  Rules.Cfg

# pages of these origins, `["*"]` for any, may ask with every method that is
# usual, `content-type` and `authorization`, and are told so for ten minutes.
# A browser sends no cookies along
def allow(origins: List<&2, String>) -> Rules.Cfg:  # noqa: L001 the Rules.Cfg constructor
  Rules.Cfg{origins, ["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE"],
    ["content-type", "authorization"], False{}, "600", []}

# the same `cfg`, with pages allowed to read these headers of a reply too:
# `Cors.exposing(["Location"], Cors.allow(..))`
def exposing(names: List<&2, String>, cfg: Rules.Cfg) -> Rules.Cfg:
  match cfg:
    case Rules.Cfg{origins, methods, headers, credentials, max_age, expose}:
      Rules.Cfg{origins, methods, headers, credentials, max_age,
        List.append(&2, String, expose, names)}

# the headers of the protocol that answer a request, which are the plugin's to
# say
def owned() -> List<&2, String>:
  ["access-control-allow-origin", "access-control-allow-credentials",
    "access-control-expose-headers", "access-control-allow-methods",
    "access-control-allow-headers", "access-control-max-age"]

# a header in front of the rest, unless it is the plugin's
def unowned.step(
  mine: Bool,
  header: Http.Header,
  rest: List<&2, Http.Header>
) -> List<&2, Http.Header>:
  match mine:
    case True{}:
      rest
    case False{}:
      header <> rest

# headers without the plugin's, which a handler or another plugin put there
def unowned(headers: List<&2, Http.Header>) -> List<&2, Http.Header>:
  match headers:
    case Nil{}:
      Nil{}
    case Con{Http.H{+name, value}, more}:
      unowned.step(Rules.cors.hit(String.to_lower(name), owned()),
        Http.H{name, value}, unowned(more))

# a reply without them
def bare(reply: Http.Reply) -> Http.Reply:
  match reply:
    case Http.Torn{why}:
      Http.Torn{why}
    case Http.Reply{status, headers, body}:
      Http.Reply{status, unowned(headers), body}

# `Vary: Origin` on a reply that the rules gave no origin: `none`. Where they
# give one that isn't `*`, they say it themselves
def varied.on(none: Bool, reply: Http.Reply) -> Http.Reply:
  match none reply:
    case False{} reply:
      reply
    case True{} Http.Torn{why}:
      Http.Torn{why}
    case True{} Http.Reply{status, headers, body}:
      Http.Reply{status, Http.H{"Vary", "Origin"} <> headers, body}

# whether the rules give a request with these headers no origin
def unnamed(cfg: Rules.Cfg, headers: List<&2, Http.Header>) -> Bool:
  match cfg:
    case Rules.Cfg{origins, _, _, credentials, _, _}:
      String.is_empty(Rules.cors.acao(origins, credentials,
        Http.headers.find(headers, "origin")))

# a reply that a cache must not give to another origin's request says so
def varied(cfg: Rules.Cfg, asked: Http.Request, reply: Http.Reply) -> Http.Reply:
  match asked:
    case Http.Bad{_}:
      reply
    case Http.Request{_, _, headers, _}:
      varied.on(unnamed(cfg, headers), reply)

# the `cfg` that is answered by: with `*` among the origins no cookies are
# allowed, as every site could read with the user's otherwise
def opened(cfg: Rules.Cfg) -> Rules.Cfg:
  match cfg:
    case Rules.Cfg{+origins, methods, headers, credentials, max_age, expose}:
      Rules.Cfg{origins, methods, headers,
        Bool.and(credentials, Bool.not(Rules.cors.star(origins))), max_age,
        expose}

# `replied`, by a `cfg` that `opened` has seen
def replied.by(
  +cfg: Rules.Cfg,
  +asked: Http.Request,
  reply: Http.Reply
) -> Http.Reply:
  varied(cfg, asked, Rules.cors.simple_req(cfg, asked, bare(reply)))

# what a request that is no preflight gets for the reply to it: the headers the
# rules give it, in place of any the reply had of them
def replied(
  cfg: Rules.Cfg,
  asked: Http.Request,
  reply: Http.Reply
) -> Http.Reply:
  replied.by(opened(cfg), asked, reply)

# what a reply that ezhttp's server writes itself gets (a 400, 408, 413 or 431,
# which no plugin sees): the same, for the headers it read of the request, none
# when it read none. Pass `adorn(cfg)` to http.serve_forever_octets_adorned
def adorn(
  +cfg: Rules.Cfg
) -> List<&2, Http.Header> -> Http.Reply -> Http.Reply:
  headers => reply =>
    replied(cfg, Http.Request{"", "", headers, ""}, reply)

# a preflight is answered here, any other request by what answers it
def answered(
  preflight: Bool,
  +cfg: Rules.Cfg,
  +asked: Http.Request,
  answer: Unit -> IO(Http.Reply)
) -> IO(Http.Reply):
  match preflight:
    case True{}:
      IO.pure(Http.Reply, Rules.cors.preflight_req(opened(cfg), asked))
    case False{}:
      IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
        reply => IO.pure(Http.Reply, replied(cfg, asked, reply)))

# the plugin
def plugin(
  +cfg: Rules.Cfg
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  +asked => answer =>
    answered(Rules.cors.is_preflight(asked), cfg, asked, answer)
