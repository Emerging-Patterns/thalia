# proofs of laws/StarSendsNoCookies.bend
import Base
import ezhttp@0.60.0.0/src/cors.bend as Rules
import ezhttp@0.60.0.0/src/http.bend as Http
import ../laws/StarSendsNoCookies.bend as Laws
import ../laws/defs/Open.bend as Open
import ../main.bend as Cors
import ./lemmas/Opened.bend as Opened

# with `*` and no credentials every origin is answered `*`
law all_star:
  for +origins: List<&2, String>
  for +origin: String
  for +stars: {Rules.cors.star(origins) == True{} : Bool}
  {Rules.cors.acao(origins, False{}, origin) == "*" : String}

def all_star(origins, origin, stars):
  %Equal.sym(Bool, Rules.cors.star(origins), True{}, stars) :
    {Rules.cors.acao.ok(origins, False{}, origin,
      Bool.or(_, Rules.cors.hit(origin, origins))) == "*" : String}
  %Equal.sym(Bool, Rules.cors.star(origins), True{}, stars) :
    {Rules.cors.acao.star(origin, _) == "*" : String}
  {==}

# a header the plugin does not take off allows no cookies and names no origin
law kept_may:
  for +origin: Bool
  for +credit: Bool
  for rest: Unit -> Bool
  for +star: Bool
  for +kept: {Rules.cors.hit.step(origin, _u =>
    Rules.cors.hit.step(credit, rest)) == False{} : Bool}
  {Open.may(credit, origin, star) == True{} : Bool}

def kept_may(origin, credit, _rest, _star, kept):
  match origin:
    case True{}:
      Empty.absurd({Open.may(credit, True{}, _star) == True{} : Bool},
        Opened.impossible(kept))
    case False{}:
      match credit:
        case True{}:
          Empty.absurd({Open.may(True{}, False{}, _star) == True{} : Bool},
            Opened.impossible(kept))
        case False{}:
          {==}

# one header more, kept or taken off
law step_open:
  for +taken: Bool
  for +name: String
  for +value: String
  for +rest: List<&2, Http.Header>
  for +which: {Rules.cors.hit(String.to_lower(name), Cors.owned()) == taken
    : Bool}
  for +after: {Open.all(rest) == True{} : Bool}
  {Open.all(Cors.unowned.step(taken, Http.H{name, value}, rest)) == True{}
    : Bool}

def step_open(taken, name, value, rest, which, after):
  match taken:
    case True{}:
      after
    case False{}:
      %Equal.sym(Bool, Open.may(
          String.eq("access-control-allow-credentials", String.to_lower(name)),
          String.eq("access-control-allow-origin", String.to_lower(name)),
          String.eq(value, "*")), True{},
        kept_may(
          String.eq("access-control-allow-origin", String.to_lower(name)),
          String.eq("access-control-allow-credentials", String.to_lower(name)),
          _u => Rules.cors.hit(String.to_lower(name), [
            "access-control-expose-headers", "access-control-allow-methods",
            "access-control-allow-headers", "access-control-max-age"]),
          String.eq(value, "*"), which)) :
        {Bool.and(_, Open.all(rest)) == True{} : Bool}
      after

# what is left of a reply's own headers
law unowned_open:
  for +had: List<&2, Http.Header>
  {Open.all(Cors.unowned(had)) == True{} : Bool}

def unowned_open(had):
  match had:
    case Nil{}:
      {==}
    case Con{Http.H{+name, +value}, +more}:
      step_open(Rules.cors.hit(String.to_lower(name), Cors.owned()), name,
        value, Cors.unowned(more), {==}, unowned_open(more))

# a reply without the plugin's headers
law bare_open:
  for +reply: Http.Reply
  {Open.open(Cors.bare(reply)) == True{} : Bool}

def bare_open(reply):
  match reply:
    case Http.Torn{_}:
      {==}
    case Http.Reply{_, +had, _}:
      unowned_open(had)

# the rules' headers for `*` in front of such a reply
law star_open:
  for +reply: Http.Reply
  for +expose: List<&2, String>
  for +none: Bool
  {Open.open(Rules.cors.simple.skip(True{}, Cors.bare(reply),
      Rules.cors.expose_of([Http.H{"Access-Control-Allow-Origin", "*"}], expose,
        none))) == True{} : Bool}

def star_open(reply, _expose, none):
  match reply:
    case Http.Torn{_}:
      {==}
    case Http.Reply{_, +had, _}:
      match none:
        case True{}:
          unowned_open(had)
        case False{}:
          unowned_open(had)

# a preflight's answer once the origin is `*`
law headers_open:
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +max_age: String
  for +asked: String
  for +ok: Bool
  {Open.open(Rules.cors.preflight.headers("*", methods, allowed, False{},
      max_age, asked, ok)) == True{} : Bool}

def headers_open(_methods, _allowed, _max_age, _asked, ok):
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

# the same after the method has been looked at
law method_open:
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +max_age: String
  for +asked: String
  for +method: String
  for +ok: Bool
  {Open.open(Rules.cors.preflight.method("*", methods, allowed, False{},
      max_age, asked, method, ok)) == True{} : Bool}

def method_open(methods, allowed, max_age, asked, _method, ok):
  match ok:
    case False{}:
      {==}
    case True{}:
      headers_open(methods, allowed, max_age, asked,
        Rules.cors.headers_ok(asked, allowed))

def Laws.replies_uncredited(
  origins,
  _methods,
  _allowed,
  credentials,
  _max_age,
  _expose,
  _asked,
  _reply,
  stars
):
  %Equal.sym(Bool, Rules.cors.star(origins), True{}, stars) :
    {Cors.replied.by(Rules.Cfg{origins, _methods, _allowed,
        Bool.and(credentials, Bool.not(_)), _max_age, _expose}, _asked, _reply)
      == Cors.replied.by(Rules.Cfg{origins, _methods, _allowed,
        Bool.and(False{}, Bool.not(_)), _max_age, _expose}, _asked, _reply)
      : Http.Reply}
  %Equal.sym(Bool, Bool.and(credentials, False{}), False{},
    Opened.and_false(credentials)) :
    {Cors.replied.by(Rules.Cfg{origins, _methods, _allowed, _, _max_age,
        _expose}, _asked, _reply)
      == Cors.replied.by(Rules.Cfg{origins, _methods, _allowed, False{},
        _max_age, _expose}, _asked, _reply) : Http.Reply}
  {==}

def Laws.preflights_uncredited(
  origins,
  methods,
  allowed,
  credentials,
  max_age,
  expose,
  asked,
  answer,
  preflight,
  stars
):
  %Equal.sym(Bool, Rules.cors.is_preflight(asked), True{}, preflight) :
    {Cors.answered(_, Rules.Cfg{origins, methods, allowed, credentials,
        max_age, expose}, asked, answer)
      == IO.pure(Http.Reply, Rules.cors.preflight_req(Rules.Cfg{origins,
        methods, allowed, False{}, max_age, expose}, asked)) : IO(Http.Reply)}
  %Equal.sym(Bool, Rules.cors.star(origins), True{}, stars) :
    {IO.pure(Http.Reply, Rules.cors.preflight_req(Rules.Cfg{origins, methods,
        allowed, Bool.and(credentials, Bool.not(_)), max_age, expose}, asked))
      == IO.pure(Http.Reply, Rules.cors.preflight_req(Rules.Cfg{origins,
        methods, allowed, False{}, max_age, expose}, asked)) : IO(Http.Reply)}
  %Equal.sym(Bool, Bool.and(credentials, False{}), False{},
    Opened.and_false(credentials)) :
    {IO.pure(Http.Reply, Rules.cors.preflight_req(Rules.Cfg{origins, methods,
        allowed, _, max_age, expose}, asked))
      == IO.pure(Http.Reply, Rules.cors.preflight_req(Rules.Cfg{origins,
        methods, allowed, False{}, max_age, expose}, asked)) : IO(Http.Reply)}
  {==}

# the reply of a request with `*` and no credentials
law open_by:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +max_age: String
  for +expose: List<&2, String>
  for +asked: Http.Request
  for +reply: Http.Reply
  for +stars: {Rules.cors.star(origins) == True{} : Bool}
  {Open.open(Cors.replied.by(Rules.Cfg{origins, methods, allowed, False{},
      max_age, expose}, asked, reply)) == True{} : Bool}

def open_by(origins, methods, allowed, max_age, expose, asked, reply, stars):
  match asked:
    case Http.Bad{_}:
      bare_open(reply)
    case Http.Request{_, _, +headers, _}:
      +origin = Http.headers.find(headers, "origin")
      %Equal.sym(String, Rules.cors.acao(origins, False{}, origin), "*",
        all_star(origins, origin, stars)) :
        {Open.open(Cors.varied.on(String.is_empty(_), Rules.cors.simple.add(
          Cors.bare(reply), _, False{}, expose,
          Bool.not(String.is_empty(_))))) == True{} : Bool}
      star_open(reply, expose, List.is_empty(&2, String, expose))

def Laws.replies_open(
  origins,
  methods,
  allowed,
  credentials,
  max_age,
  expose,
  asked,
  reply,
  stars
):
  %Equal.sym(Http.Reply,
    Cors.replied(Rules.Cfg{origins, methods, allowed, credentials, max_age,
      expose}, asked, reply),
    Cors.replied(Rules.Cfg{origins, methods, allowed, False{}, max_age,
      expose}, asked, reply),
    Laws.replies_uncredited(origins, methods, allowed, credentials, max_age,
      expose, asked, reply, stars)) :
    {Open.open(_) == True{} : Bool}
  %Equal.sym(Bool, Rules.cors.star(origins), True{}, stars) :
    {Open.open(Cors.replied.by(Rules.Cfg{origins, methods, allowed,
      Bool.and(False{}, Bool.not(_)), max_age, expose}, asked, reply))
      == True{} : Bool}
  open_by(origins, methods, allowed, max_age, expose, asked, reply, stars)

def Laws.preflights_open(
  origins,
  methods,
  allowed,
  max_age,
  _expose,
  asked,
  stars
):
  match asked:
    case Http.Bad{_}:
      {==}
    case Http.Request{_, _, +headers, _}:
      +origin = Http.headers.find(headers, "origin")
      +method = Http.headers.find(headers, "access-control-request-method")
      +wanted = Http.headers.find(headers, "access-control-request-headers")
      %Equal.sym(String, Rules.cors.acao(origins, False{}, origin), "*",
        all_star(origins, origin, stars)) :
        {Open.open(Rules.cors.preflight.denied(_, methods, allowed, False{},
          max_age, wanted, method, String.is_empty(_))) == True{} : Bool}
      method_open(methods, allowed, max_age, wanted, method,
        Rules.cors.hit(method, methods))

def Laws.own_open(
  origins,
  methods,
  allowed,
  credentials,
  max_age,
  expose,
  headers,
  reply,
  stars
):
  Laws.replies_open(origins, methods, allowed, credentials, max_age, expose,
    Http.Request{"", "", headers, ""}, reply, stars)

def Laws.others_replied(
  origins,
  methods,
  allowed,
  credentials,
  max_age,
  expose,
  asked,
  reply,
  plain
):
  %Equal.sym(Bool, Bool.and(credentials, Bool.not(Rules.cors.star(origins))),
    credentials, Opened.kept(credentials, Rules.cors.star(origins), plain)) :
    {Cors.replied.by(Rules.Cfg{origins, methods, allowed, _, max_age, expose},
        asked, reply)
      == Cors.replied.by(Rules.Cfg{origins, methods, allowed, credentials,
        max_age, expose}, asked, reply) : Http.Reply}
  {==}

def Laws.others_preflighted(
  origins,
  methods,
  allowed,
  credentials,
  max_age,
  expose,
  asked,
  answer,
  preflight,
  plain
):
  %Equal.sym(Bool, Rules.cors.is_preflight(asked), True{}, preflight) :
    {Cors.answered(_, Rules.Cfg{origins, methods, allowed, credentials,
        max_age, expose}, asked, answer)
      == IO.pure(Http.Reply, Rules.cors.preflight_req(Rules.Cfg{origins,
        methods, allowed, credentials, max_age, expose}, asked))
      : IO(Http.Reply)}
  %Equal.sym(Bool, Bool.and(credentials, Bool.not(Rules.cors.star(origins))),
    credentials, Opened.kept(credentials, Rules.cors.star(origins), plain)) :
    {IO.pure(Http.Reply, Rules.cors.preflight_req(Rules.Cfg{origins, methods,
        allowed, _, max_age, expose}, asked))
      == IO.pure(Http.Reply, Rules.cors.preflight_req(Rules.Cfg{origins,
        methods, allowed, credentials, max_age, expose}, asked))
      : IO(Http.Reply)}
  {==}
