# thalia-log: writes a line to stdout for each request a thalia API answers.
#
# A plugin of thalia's. A line has the request's method, its path, the status
# and the milliseconds it took. One that stdout cannot take now is dropped, and
# the server goes on.
#
#   T.serve_with([Log.requests()], ...)
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/log.bend as Log
import ./src/step.bend as Step

# the plugin, writing with ezhttp's log. No law reaches it, as the log is
# foreign code.
def requests() -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):  # noqa: L001 foreign
  Step.requests.by(Log.log.out)
