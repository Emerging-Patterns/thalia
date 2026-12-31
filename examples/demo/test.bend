# examples/demo asked without a server: a test calls T.serve with what ezhttp's
# server would hand it. It ends with exit code 1 at the first answer that is not
# the one wanted.
#
#   bend examples/demo/test.bend
import Base
import ezhttp@0.62.0.0/src/http.bend as Msg
import ezhttp@0.62.0.0/src/wirespec.bend as Wire
import ../../main.bend as T
import ./main.bend as App

# one request to the app, its body labelled as JSON
def ask(method: String, target: String, body: String) -> IO(Msg.Reply):
  T.serve("demo", "1.0.0", App.routes(), method, target,
    [Msg.H{"content-type", "application/json"}], Wire.wire.octets(body))

# a reply as one text: its status and its body
def line(reply: Msg.Reply) -> String:
  match reply:
    case Msg.Torn{why}:
      why
    case Msg.Reply{status, _, body}:
      U32.show(status) ++ " " ++ body

# ends the test unless the two are the same
def same(ok: Bool, want: String, got: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.die(Unit, 1, "wanted " ++ want ++ "\n   got " ++ got)

# one text is what is wanted of it
def must(+want: String, +got: String) -> IO(Unit):
  same(String.eq(want, got), want, got)

# asks, and holds the answer against the one wanted
def expect(want: String, act: IO(Msg.Reply)) -> IO(Unit):
  IO.bind(Msg.Reply, Unit, act, reply => must(want, line(reply)))

# what a handler answered, when it is a Bool
def answer(reply: T.Reply<Bool>) -> String:
  match reply:
    case T.Ok{True{}}:
      "true"
    case T.Ok{False{}}:
      "false"
    case _:
      "refused"

# the requests
def main() -> IO(Unit):
  do IO<Unit>:
    # a handler is a function: it can be called with its inputs
    less : T.Reply<Bool> <- App.less(T.minus(3), T.plus(2))
    must("true", answer(less))
    # the whole app: routes, inputs, checks and the JSON of the answer
    expect("200 {\"text\":\"hihi\",\"length\":4}",
      ask("GET", "/echo/hi?times=2", ""))
    expect("200 {\"times\":3,\"rest\":1}",
      ask("POST", "/divide", "{\"a\":7,\"b\":2}"))
    expect("400 {\"detail\":\"b is 0\"}",
      ask("POST", "/divide", "{\"a\":7,\"b\":0}"))
    expect("200 \"grüß bend\"",
      ask("PUT", "/greeting/bend", "{\"word\":\"grüß\"}"))
    expect("404 {\"detail\":\"Not Found\"}", ask("GET", "/nothing", ""))
    IO.print("ok")
