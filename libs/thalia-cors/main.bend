# thalia-cors: a plugin of thalia's that lets pages of other origins ask an API,
# by the Fetch standard's CORS protocol (ezhttp's src/cors.bend has the rules).
#
#   T.serve_with([Cors.plugin(Cors.allow(["https://app.example"]))], ...)
import Base
import ezhttp@0.48.0.0/src/cors.bend as Rules
import ezhttp@0.48.0.0/src/http.bend as Http

# who may ask, with what, and what they may read
def Cfg() -> Data:  # noqa: L001 re-export of the type Rules.Cfg
  Rules.Cfg

# pages of these origins, `["*"]` for any, may ask with every method that is
# usual, `content-type` and `authorization`, and are told so for ten minutes.
# A browser sends no cookies along
def allow(origins: List<&2, String>) -> Rules.Cfg:  # noqa: L001 the Rules.Cfg constructor
  Rules.Cfg{origins, ["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE"],
    ["content-type", "authorization"], False{}, "600", []}

# a preflight is answered here, any other request by what answers it
def answered(
  preflight: Bool,
  +cfg: Rules.Cfg,
  +asked: Http.Request,
  answer: Unit -> IO(Http.Reply)
) -> IO(Http.Reply):
  match preflight:
    case True{}:
      IO.pure(Http.Reply, Rules.cors.preflight_req(cfg, asked))
    case False{}:
      IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
        reply => IO.pure(Http.Reply, Rules.cors.simple_req(cfg, asked, reply)))

# the plugin
def plugin(
  +cfg: Rules.Cfg
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  +asked => answer =>
    answered(Rules.cors.is_preflight(asked), cfg, asked, answer)
