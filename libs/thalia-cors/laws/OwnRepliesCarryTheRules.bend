# ezhttp's server writes some replies itself: a 400, 408, 413 or 431, which no
# plugin sees. `adorn` gives them the headers of the protocol, so that a page
# of an allowed origin can read them. It says of them what the plugin says of
# any other reply, and nothing but headers changes. Where the server has no
# headers of the request to give (a head that never ended, many 400s), no origin
# is known and none is made up: the reply gets `*` when any origin may ask, which
# is what every reply gets then, and only `Vary: Origin` otherwise. That ezhttp's
# server hands `adorn` its own replies, and keeps their status and framing, is
# its law OwnRepliesAdorned.
#
# also rests on: ezhttp's laws by `Cors` (which origins get which headers)
import Base
import ezhttp@0.61.0.0/src/cors.bend as Rules
import ezhttp@0.61.0.0/src/http.bend as Http
import ./RepliesVaryByOrigin.bend as Vary
import ./defs/Owned.bend as Owned
import ../main.bend as Cors

# `Access-Control-Expose-Headers` and what follows it
def exposed(
  +expose: List<&2, String>,
  rest: List<&2, Http.Header>,
  none: Bool
) -> List<&2, Http.Header>:
  match none:
    case True{}:
      rest
    case False{}:
      Http.H{"Access-Control-Expose-Headers", String.join(expose, ", ")} <> rest

# `Access-Control-Allow-Credentials` and what follows it
def credited(
  credentials: Bool,
  rest: List<&2, Http.Header>
) -> List<&2, Http.Header>:
  match credentials:
    case False{}:
      rest
    case True{}:
      Http.H{"Access-Control-Allow-Credentials", "true"} <> rest

# `Vary: Origin` and what follows it, unless the origin is answered `*`
def vary_unless(
  star: Bool,
  rest: List<&2, Http.Header>
) -> List<&2, Http.Header>:
  match star:
    case True{}:
      rest
    case False{}:
      Http.H{"Vary", "Origin"} <> rest

# whether cookies are allowed: asked for, and no `*` among the origins
# (laws/StarSendsNoCookies.bend)
def sent(origins: List<&2, String>, credentials: Bool) -> Bool:
  Bool.and(credentials, Bool.not(Rules.cors.star(origins)))

# the headers a reply gets when its origin is answered `acao`, "" for one that
# gets none
def fields(
  +acao: String,
  credentials: Bool,
  +expose: List<&2, String>,
  refused: Bool
) -> List<&2, Http.Header>:
  match refused:
    case True{}:
      [Http.H{"Vary", "Origin"}]
    case False{}:
      credited(credentials, vary_unless(String.eq(acao, "*"), exposed(expose,
        [Http.H{"Access-Control-Allow-Origin", acao}],
        List.is_empty(&2, String, expose))))

# the headers a reply gets when no origin is known: `any` says that every
# origin may ask
def unknown(
  any: Bool,
  +expose: List<&2, String>
) -> List<&2, Http.Header>:
  match any:
    case False{}:
      [Http.H{"Vary", "Origin"}]
    case True{}:
      exposed(expose, [Http.H{"Access-Control-Allow-Origin", "*"}],
        List.is_empty(&2, String, expose))

# LAW: a reply of the server's gets the headers of its request's origin, after
# them what it had but those of the protocol, and keeps its status and body
law given:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +headers: List<&2, Http.Header>
  for +status: U32
  for +had: List<&2, Http.Header>
  for +body: String
  {Cors.adorn(
      Rules.Cfg{origins, methods, allowed, credentials, max_age, expose})(
      headers)(Http.Reply{status, had, body})
    == Http.Reply{status, List.append(&2, Http.Header,
      fields(
        Rules.cors.acao(origins, sent(origins, credentials),
          Http.headers.find(headers, "origin")),
        sent(origins, credentials), expose,
        String.is_empty(Rules.cors.acao(origins, sent(origins, credentials),
          Http.headers.find(headers, "origin")))),
      Owned.others(had)), body}
    : Http.Reply}

# LAW: with no `Origin` to go by, no origin is named but the `*` that any
# request gets
law no_origin:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +headers: List<&2, Http.Header>
  for +status: U32
  for +had: List<&2, Http.Header>
  for +body: String
  for +absent: {Http.headers.find(headers, "origin") == "" : String}
  {Cors.adorn(
      Rules.Cfg{origins, methods, allowed, credentials, max_age, expose})(
      headers)(Http.Reply{status, had, body})
    == Http.Reply{status, List.append(&2, Http.Header,
      unknown(Rules.cors.star(origins), expose),
      Owned.others(had)), body}
    : Http.Reply}

# LAW: unless the request's origin is answered `*`, the reply says that it
# varies by it
law own_vary:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +headers: List<&2, Http.Header>
  for +reply: Http.Reply
  for +shared: {String.eq(Rules.cors.acao(origins, sent(origins, credentials),
    Http.headers.find(headers, "origin")), "*") == False{} : Bool}
  {Vary.varies(Cors.adorn(
      Rules.Cfg{origins, methods, allowed, credentials, max_age, expose})(
      headers)(reply)) == True{} : Bool}

# LAW: what is no reply is left as it is, for every `cfg`
law torn_stays:
  for +cfg: Rules.Cfg
  for +headers: List<&2, Http.Header>
  for +why: String
  {Cors.adorn(cfg)(headers)(Http.Torn{why}) == Http.Torn{why} : Http.Reply}
