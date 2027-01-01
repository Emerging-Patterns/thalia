# tests/guarded: an API that asks for a token before anything, for its document
# too, and that leaves a route out of the tools.
#
#   guarded PORT LEFT-OUT    serve on 127.0.0.1:PORT, the route of the id LEFT-OUT
#                            being no tool
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/main.bend as Http
import ezhttp@0.62.0.0/src/http.bend as Msg
import ezhttp@0.62.0.0/src/server.bend as Server
import ../../../../main.bend as T
import ../../../thalia-auth/main.bend as Auth
import ../../main.bend as Mcp

# every route
def routes() -> List<&1, T.Route()>:
  [T.get("/health", "health", "Whether it runs.", [], T.text(),
      IO.pure(T.Reply<String>, T.Ok{"ok"})),
    T.get("/echo", "echo", "The text back, and the cookie if one came.",
      [T.query(T.field("text", T.text())),
        T.cookie(T.or("session", "a cookie", T.text(), "none"))],
      T.text(), +text => +session => IO.pure(T.Reply<String>,
        T.Ok{text ++ ", " ++ session}))]

# whether a token is the one that is good
def is_good(token: String) -> IO(Bool):
  IO.pure(Bool, String.eq(token, "good"))

# what the routes answer to who shows it
def api(
  _left: String,
  method: String,
  target: String,
  headers: List<&2, Msg.Header>,
  body: Bytes.Bytes
) -> IO(Msg.Reply):
  T.serve_with([Auth.bearer([], is_good)], "guarded", "1.0.0", routes(), method,
    target, headers, body)

# one request
def handle(left: String, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  +out = left
  IO.bind(Msg.Reply, Server.Answer,
    Mcp.serve(~String, ~api, Mcp.tools.but([out], ""), out, method, target,
      headers, body),
    Server.server.text)

# serve until stopped
@unsafe def served(args: List<String>) -> IO(Unit):
  match args:
    case _prog <> port <> left <> _more:
      Http.http.serve_forever_octets(~String, ~handle, left, "127.0.0.1",
        Maybe.default(&2, U32, U32.read(port), 8000), 0, 60000)
    case _:
      IO.print_err("guarded PORT LEFT-OUT")

@unsafe def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => served(args))
