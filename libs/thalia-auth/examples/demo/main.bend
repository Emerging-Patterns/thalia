# examples/demo: an API of two routes, one of which needs a token.
#
#   demo [PORT]    serve on 127.0.0.1:PORT, 8000 when it is absent
import Base
import ezhttp@0.47.0.0/main.bend as Http
import ezhttp@0.47.0.0/src/http.bend as Msg
import ezhttp@0.47.0.0/src/server.bend as Server
import ../../../../main.bend as T
import ../../main.bend as Auth

# a greeting
def greet(+name: String) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{"hello " ++ name})

# that the server is up
def health() -> IO(T.Reply<Bool>):
  IO.pure(T.Reply<Bool>, T.Ok{True{}})

# every route
def routes() -> List<&1, T.Route()>:
  [T.get("/greet/{name}", "greet", "A greeting.",
      [T.path(T.field("name", T.text()))], T.text(), greet),
    T.get("/health", "health", "That it is up.", [], T.flag(), health)]

# whether a token is good: a program of yours looks it up, or checks what it
# is signed with
def is_good(token: String) -> IO(Bool):
  IO.pure(Bool, String.eq(token, "open-sesame"))

# the paths that need no token
def open() -> List<&2, String>:
  ["/health"]

# one request, with the plugins around the routes: the second has the document
# say which paths need a token
def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve_with([Auth.bearer(open(), is_good), Auth.documented(open())], "demo",
      "1.0.0", routes(), method, target, headers, body), Server.server.text)

# the port to serve on, 8000 unless one is given
def port(args: List<String>) -> U32:
  match args:
    case _prog <> given <> _more:
      Maybe.default(&2, U32, U32.read(given), 8000)
    case _:
      8000

# serve until stopped
@unsafe def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(),
    args => Http.http.serve_forever_octets(~Unit, ~handle, Unit{}, "127.0.0.1",
      port(args), 0, 60000))
