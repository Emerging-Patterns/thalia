# A route with a need, served with thalia's errors or, when the second argument
# is `shaped`, with an app's own: tests/needs.sh asks it what each refusal is.
import Base
import ezhttp@0.61.0.0/main.bend as Http
import ezhttp@0.61.0.0/src/http.bend as Msg
import ezhttp@0.61.0.0/src/server.bend as Server
import ../main.bend as T

# what a name is good for: "no" is refused with a header, "odd" with a problem
def judged(+name: String, refused: Bool, odd: Bool) -> T.Reply<String>:
  match refused odd:
    case True{} _:
      T.with_headers(String, [("X-Why", "name")], T.No{403, "Not you."})
    case False{} True{}:
      T.Wrong{409, [T.Problem{"value_error", ["header", "X-Name"], "Too odd"}]}
    case False{} False{}:
      T.Ok{name}

# who asks, by a header
def named() -> T.Needs<String>:
  T.Needs{[T.header(T.field("X-Name", T.text()))], (401, "Not signed in."),
    [(403, "Not you."), (409, "Odd.")],
    +name => IO.pure(T.Reply<String>,
      judged(name, String.eq(name, "no"), String.eq(name, "odd")))}

# the name back
def back(+name: String) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{name})

# every route
def routes() -> List<&1, T.Route()>:
  [T.route_for(String, named(), "POST", "/me", "me", "", [
      T.body(T.field("x", T.text()))], 200, T.text(), name => _x => back(name))]

# an app's shape of errors
def problem() -> T.Shape():
  T.named("Problem", T.record([T.field("code", T.whole()),
    T.field("says", T.text())]))

# what the app says of why
def says(why: T.Why) -> String:
  match why:
    case T.Reason{text}:
      text
    case T.Problems{_}:
      "problems"

# an error of the app's
def told(+status: U32, +why: T.Why) -> T.Of(problem()):
  T.make(problem())("code", status, "says", says(why))

# the app's errors
def errors() -> T.Errors():
  T.errors(problem(), told)

# one request, by whether errors are the app's
def answer(shaped: Bool, req: Server.Raw) -> IO(Msg.Reply):
  match shaped req:
    case True{} Server.Raw{method, target, headers, body}:
      T.serve_errors(errors(), [], "needs", "1", routes(), method, target,
        headers, body)
    case False{} Server.Raw{method, target, headers, body}:
      T.serve("needs", "1", routes(), method, target, headers, body)

# one request, by ezhttp's server
def handle(shaped: Bool, req: Server.Raw) -> IO(Server.Answer):
  IO.bind(Msg.Reply, Server.Answer, answer(shaped, req), Server.server.text)

# the port to serve on, and whether errors are the app's
def asked(args: List<String>) -> U32 & Bool:
  match args:
    case _prog <> port <> kind <> _more:
      (Maybe.default(&2, U32, U32.read(port), 8000), String.eq(kind, "shaped"))
    case _:
      (8000, False{})

# serve until stopped
def serve(on: U32 & Bool) -> IO(Unit):
  (port, shaped) = on
  Http.http.serve_forever_octets(~Bool, ~handle, shaped, "127.0.0.1", port, 0,
    60000)

# serve as the arguments say
@unsafe def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => serve(asked(args)))
