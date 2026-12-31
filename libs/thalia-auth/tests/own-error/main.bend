# the app that tests/own-error.sh asks: errors of the app's own shape, the
# plugin's 401 among them. The argument `by-route` opens by route, any other by
# path
#
#   own-error PORT HOW
import Base
import ezhttp@0.62.0.0/main.bend as Http
import ezhttp@0.62.0.0/src/http.bend as Msg
import ezhttp@0.62.0.0/src/server.bend as Server
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../../../../main.bend as T
import ../../main.bend as Auth

# the app's shape of errors
def problem() -> T.Shape():
  T.named("Problem", T.record([T.field("code", T.whole()),
    T.field("message", T.text())]))

# what the app says of why
def message(why: T.Why) -> String:
  match why:
    case T.Reason{text}:
      text
    case T.Problems{_}:
      "Wrong request"

# an error of the app's
def told(+status: U32, +why: T.Why) -> T.Of(problem()):
  T.make(problem())("code", status, "message", message(why))

# the same, for the refusal that the plugin makes itself
def denied() -> Value.Json:
  Json.obj([("code", Json.num("401")),
    ("message", Json.str("Not authenticated"))])

# the answer of the one route
def hello() -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{"hello"})

# every route
def routes() -> List<&1, T.Route()>:
  [T.get("/hello", "hello", "Behind the token.", [], T.text(), hello())]

# the one good token
def is_good(token: String) -> IO(Bool):
  IO.pure(Bool, String.eq(token, "open-sesame"))

# the two plugins, by path or by route
def plugins(by_route: Bool) -> List<&1, T.Plugin()>:
  match by_route:
    case True{}:
      [Auth.bearer_for_with(denied(), T.asked(routes()), [],
          ["/openapi.json"], is_good),
        Auth.documented_for_with(denied(), T.asked(routes()), [])]
    case False{}:
      [Auth.bearer_with(denied(), ["/openapi.json"], is_good),
        Auth.documented_with(denied(), ["/openapi.json"])]

# one request
def handle(by_route: Bool, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve_errors(T.errors(problem(), told), plugins(by_route), "own-error",
      "1.0.0", routes())(method, target, headers, body),
    Server.server.text)

# serve until stopped
def served(port: U32, by_route: Bool) -> IO(Unit):
  Http.http.serve_forever_octets(~Bool, ~handle, by_route, "127.0.0.1", port, 0,
    60000)

# the port and how, from the arguments
@unsafe def run(args: List<String>) -> IO(Unit):
  match args:
    case _prog <> port <> how <> _more:
      served(Maybe.default(&2, U32, U32.read(port), 8000),
        String.eq(how, "by-route"))
    case _:
      IO.print("usage: own-error PORT HOW")

# start
@unsafe def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), run)
