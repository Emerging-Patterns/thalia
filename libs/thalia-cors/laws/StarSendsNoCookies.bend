# With `*` among the origins, `credentials` counts as `False{}`, for the origins
# named beside it too: a `cfg` that lets every site ask lets none of them ask
# with the user's cookies. So no reply, to a simple request, to a preflight or
# from `adorn`, has `Access-Control-Allow-Credentials`, and none names an origin
# but `*`; a browser refuses it to a page that sent cookies, and the others read
# it as they did. A `cfg` without `*` is answered by the rules as it is given.
#
# also rests on: ezhttp's laws by `Cors` (which origins get which headers)
import Base
import ezhttp@0.61.0.0/src/cors.bend as Rules
import ezhttp@0.61.0.0/src/http.bend as Http
import ./defs/Open.bend as Open
import ../main.bend as Cors

# LAW: with `*`, a request that is no preflight is answered as with
# `credentials` off
law replies_uncredited:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +asked: Http.Request
  for +reply: Http.Reply
  for +stars: {Rules.cors.star(origins) == True{} : Bool}
  {Cors.replied(Rules.Cfg{origins, methods, allowed, credentials, max_age,
      expose}, asked, reply)
    == Cors.replied(Rules.Cfg{origins, methods, allowed, False{}, max_age,
      expose}, asked, reply) : Http.Reply}

# LAW: so is a preflight
law preflights_uncredited:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +preflight: {Rules.cors.is_preflight(asked) == True{} : Bool}
  for +stars: {Rules.cors.star(origins) == True{} : Bool}
  {Cors.plugin(Rules.Cfg{origins, methods, allowed, credentials, max_age,
      expose})(asked)(answer)
    == IO.pure(Http.Reply, Rules.cors.preflight_req(Rules.Cfg{origins, methods,
      allowed, False{}, max_age, expose}, asked)) : IO(Http.Reply)}

# LAW: with `*`, a reply to a request that is no preflight allows no cookies and
# names no origin, whatever the request and whatever the reply had
law replies_open:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +asked: Http.Request
  for +reply: Http.Reply
  for +stars: {Rules.cors.star(origins) == True{} : Bool}
  {Open.open(Cors.replied(Rules.Cfg{origins, methods, allowed, credentials,
      max_age, expose}, asked, reply)) == True{} : Bool}

# LAW: nor does a preflight's (the one `preflights_uncredited` gives)
law preflights_open:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +max_age: String
  for +expose: List<&2, String>
  for +asked: Http.Request
  for +stars: {Rules.cors.star(origins) == True{} : Bool}
  {Open.open(Rules.cors.preflight_req(Rules.Cfg{origins, methods, allowed,
      False{}, max_age, expose}, asked)) == True{} : Bool}

# LAW: nor does one of the server's own
law own_open:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +headers: List<&2, Http.Header>
  for +reply: Http.Reply
  for +stars: {Rules.cors.star(origins) == True{} : Bool}
  {Open.open(Cors.adorn(Rules.Cfg{origins, methods, allowed, credentials,
      max_age, expose})(headers)(reply)) == True{} : Bool}

# LAW: without `*`, a request that is no preflight is answered by the `cfg` as
# it is given
law others_replied:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +asked: Http.Request
  for +reply: Http.Reply
  for +plain: {Rules.cors.star(origins) == False{} : Bool}
  {Cors.replied(Rules.Cfg{origins, methods, allowed, credentials, max_age,
      expose}, asked, reply)
    == Cors.varied(Rules.Cfg{origins, methods, allowed, credentials, max_age,
      expose}, asked, Rules.cors.simple_req(Rules.Cfg{origins, methods, allowed,
      credentials, max_age, expose}, asked, Cors.bare(reply))) : Http.Reply}

# LAW: and so is a preflight
law others_preflighted:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +preflight: {Rules.cors.is_preflight(asked) == True{} : Bool}
  for +plain: {Rules.cors.star(origins) == False{} : Bool}
  {Cors.plugin(Rules.Cfg{origins, methods, allowed, credentials, max_age,
      expose})(asked)(answer)
    == IO.pure(Http.Reply, Rules.cors.preflight_req(Rules.Cfg{origins, methods,
      allowed, credentials, max_age, expose}, asked)) : IO(Http.Reply)}
