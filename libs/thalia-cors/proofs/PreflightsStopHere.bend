# proofs of laws/PreflightsStopHere.bend
import Base
import ezhttp@0.57.0.0/src/cors.bend as Rules
import ezhttp@0.57.0.0/src/http.bend as Http
import ../laws/PreflightsStopHere.bend as Laws
import ../main.bend as Cors

def Laws.preflight_here(cfg, asked, answer, preflight):
  %Equal.sym(Bool, Rules.cors.is_preflight(asked), True{}, preflight) :
    {Cors.answered(_, cfg, asked, answer)
      == IO.pure(Http.Reply, Rules.cors.preflight_req(Cors.opened(cfg), asked))
      : IO(Http.Reply)}
  {==}

def Laws.others_go_on(cfg, asked, answer, other):
  %Equal.sym(Bool, Rules.cors.is_preflight(asked), False{}, other) :
    {Cors.answered(_, cfg, asked, answer)
      == IO.bind(Http.Reply, Http.Reply, answer(Unit{}), reply =>
        IO.pure(Http.Reply, Cors.replied(cfg, asked, reply)))
      : IO(Http.Reply)}
  {==}
