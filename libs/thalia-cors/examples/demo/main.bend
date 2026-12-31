# examples/demo: an API of one route that pages of one other origin may ask.
#
#   demo [PORT]    serve on 127.0.0.1:PORT, 8000 when it is absent
import Base
import ezhttp@0.60.0.0/main.bend as Http
import ezhttp@0.60.0.0/src/http.bend as Msg
import ezhttp@0.60.0.0/src/server.bend as Server
import ../../../../main.bend as T
import ../../main.bend as Cors

# a greeting
def greet(+name: String) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{"hello " ++ name})

# who may ask: the plugin and the server's own replies go by the same
def cfg() -> Cors.Cfg():
  Cors.allow(["https://app.example"])

# every route
def routes() -> List<&1, T.Route()>:
  [T.get("/greet/{name}", "greet", "A greeting.",
    [T.path(T.field("name", T.text()))], T.text(), greet)]

# one request, with the plugin around the routes
def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve_with([Cors.plugin(cfg())], "demo", "1.0.0", routes(), method,
      target, headers, body), Server.server.text)

# the port to serve on, 8000 unless one is given
def port(args: List<String>) -> U32:
  match args:
    case _prog <> given <> _more:
      Maybe.default(&2, U32, U32.read(given), 8000)
    case _:
      8000

# serve until stopped, a body of over 1000000 octets refused. The plugin sees
# none of the server's own replies, so `adorn` gives them the headers
@unsafe def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(),
    args => Http.http.serve_forever_octets_adorned(~Unit, ~handle,
      ~Cors.adorn(cfg()), Unit{}, "127.0.0.1", port(args), 0, 60000, 1000000))
