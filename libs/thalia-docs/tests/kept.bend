# The servers tests/kept.sh asks: one API, its document closed, behind
# thalia-auth, with the document kept or not. The token is "open-sesame".
#
#   kept PORT HOW    HOW is one of
#     no             nothing is kept
#     kept           `prepared` and `document`, as the reference has them
#     refused        `prepared` given the token's plugin, which refuses it
#     errors         `prepared.errors`, with errors of the app's own
#     errors-no      the same API, nothing kept
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.60.0.0/main.bend as Http
import ezhttp@0.60.0.0/src/http.bend as Msg
import ezhttp@0.60.0.0/src/server.bend as Server
import ../../../main.bend as T
import ../../thalia-auth/main.bend as Auth
import ../main.bend as Docs

# the number asked for
def same(+n: U32) -> IO(T.Reply<U32>):
  IO.pure(T.Reply<U32>, T.Ok{n})

# every route
def routes() -> List<&1, T.Route()>:
  [T.get("/items/{n}", "look", "A number.", [T.path(T.field("n", T.whole()))],
    T.whole(), same)]

# what needs no token: not the document
def open() -> List<&2, String>:
  []

# whether a token is good
def is_good(token: String) -> IO(Bool):
  IO.pure(Bool, String.eq(token, "open-sesame"))

# an error of the app's: whether there is one
def told(+_status: U32, +_why: T.Why) -> Bool:
  True{}

# the plugins of a request, `made` being what `prepared` got
def plugins(made: Msg.Reply) -> List<&1, T.Plugin()>:
  [Docs.scalar("/docs"), Docs.swagger("/swagger"),
    Auth.bearer(open(), is_good), Docs.document(made), Auth.documented(open())]

# the reply, with errors of thalia's or of the app's own
def answered(
  own: Bool,
  made: Msg.Reply,
  method: String,
  target: String,
  headers: List<&2, Msg.Header>,
  body: Bytes.Bytes
) -> IO(Msg.Reply):
  match own:
    case True{}:
      T.serve_errors(T.errors(T.flag(), told), plugins(made), "kept", "1.0.0",
        routes())(method, target, headers, body)
    case False{}:
      T.serve_with(plugins(made), "kept", "1.0.0", routes(), method, target,
        headers, body)

# what a server is given: whose errors, and what was made
type State is Data:
  State{own: Bool, made: Msg.Reply}

# one request
def handle(state: State, req: Server.Raw) -> IO(Server.Answer):
  State{own, made} = state
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    answered(own, made, method, target, headers, body), Server.server.text)

# what is made before serving, as HOW says
def made(how: String) -> IO(State):
  match how:
    case "kept":
      IO.bind(Msg.Reply, State,
        Docs.prepared(T.serve_with([Auth.documented(open())], "kept", "1.0.0",
          routes())),
        reply => IO.pure(State, State{False{}, reply}))
    case "refused":
      IO.bind(Msg.Reply, State,
        Docs.prepared(T.serve_with([Auth.bearer(open(), is_good)], "kept",
          "1.0.0", routes())),
        reply => IO.pure(State, State{False{}, reply}))
    case "errors":
      IO.bind(Msg.Reply, State,
        Docs.prepared.errors(T.serve_errors(T.errors(T.flag(), told),
          [Auth.documented(open())], "kept", "1.0.0", routes())),
        reply => IO.pure(State, State{True{}, reply}))
    case "errors-no":
      IO.pure(State, State{True{}, Msg.Torn{"nothing is kept"}})
    case _:
      IO.pure(State, State{False{}, Msg.Torn{"nothing is kept"}})

# serve until stopped
def served(port: U32, state: State) -> IO(Unit):
  Http.http.serve_forever_octets(~State, ~handle, state, "127.0.0.1", port, 0,
    60000)

# the port and how, from the arguments
@unsafe def run(args: List<String>) -> IO(Unit):
  match args:
    case _prog <> port <> how <> _more:
      IO.bind(State, Unit, made(how),
        state => served(Maybe.default(&2, U32, U32.read(port), 8000), state))
    case _:
      IO.print("usage: kept PORT HOW")

# start
@unsafe def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), run)
