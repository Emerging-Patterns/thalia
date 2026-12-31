# A preflight, the OPTIONS a browser sends to ask whether it may, is answered by
# the plugin alone: no route is asked, whatever the routes are. Any other
# request is answered as it would be, with the headers of the protocol added.
# Which headers those are, and which origins get them, is ezhttp's
# (laws/CorsAllowedPreflightIs200.bend, laws/CorsRefusedLeavesReply.bend and
# the others by Cors). The `cfg` they are given is `opened`, which takes
# `credentials` off beside a `*` (laws/StarSendsNoCookies.bend).
import Base
import ezhttp@0.62.0.0/src/cors.bend as Rules
import ezhttp@0.62.0.0/src/http.bend as Http
import ../main.bend as Cors

# LAW: a preflight is answered by the rules, and what answers isn't asked
law preflight_here:
  for +cfg: Rules.Cfg
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +preflight: {Rules.cors.is_preflight(asked) == True{} : Bool}
  {Cors.plugin(cfg)(asked)(answer)
    == IO.pure(Http.Reply, Rules.cors.preflight_req(Cors.opened(cfg), asked))
    : IO(Http.Reply)}

# LAW: any other is, once, and its reply gets the headers
law others_go_on:
  for +cfg: Rules.Cfg
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +other: {Rules.cors.is_preflight(asked) == False{} : Bool}
  {Cors.plugin(cfg)(asked)(answer)
    == IO.bind(Http.Reply, Http.Reply, answer(Unit{}), reply =>
      IO.pure(Http.Reply, Cors.replied(cfg, asked, reply)))
    : IO(Http.Reply)}
