# examples/demo: an API whose notes anyone may read and only who has a token may
# add to, a greeting that needs one, and pages of one origin let in.
#
#   demo [PORT]    serve on 127.0.0.1:PORT, 8000 when it is absent
import Base
import ezhttp@0.49.0.0/main.bend as Http
import ezhttp@0.49.0.0/src/http.bend as Msg
import ezhttp@0.49.0.0/src/server.bend as Server
import ../../../../main.bend as T
import ../../../thalia-cors/main.bend as Cors
import ../../main.bend as Auth

# a greeting
def greet(+name: String) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{"hello " ++ name})

# that the server is up
def health() -> IO(T.Reply<Bool>):
  IO.pure(T.Reply<Bool>, T.Ok{True{}})

# the notes there are
def notes() -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{"a note"})

# one more note
def add() -> IO(T.Reply<Bool>):
  IO.pure(T.Reply<Bool>, T.Ok{True{}})

# every route
def routes() -> List<&1, T.Route()>:
  [T.get("/greet/{name}", "greet", "A greeting.",
      [T.path(T.field("name", T.text()))], T.text(), greet),
    T.get("/health", "health", "That it is up.", [], T.flag(), health),
    T.get("/notes", "notes", "The notes.", [], T.text(), notes()),
    T.post("/notes", "add", "One more note.", [], T.flag(), add())]

# whether a token is good: a program of yours looks it up, or checks what it
# is signed with
def is_good(token: String) -> IO(Bool):
  IO.pure(Bool, String.eq(token, "open-sesame"))

# what needs no token: the notes to be read, and every method of /health
def open() -> List<&2, String>:
  ["GET /notes", "/health"]

# one request, with the plugins around the routes. thalia-cors is first, as a
# browser sends a preflight without the token; the last has the document say
# which operations need one
def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve_with([Cors.plugin(Cors.allow(["https://app.example"])),
        Auth.bearer(open(), is_good), Auth.documented(open())], "demo", "1.0.0",
      routes(), method, target, headers, body), Server.server.text)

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
