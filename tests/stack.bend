# A server for tests/stack.sh: bodies and answers of many items, to see that a
# JavaScript build lives through them on the stack it is given.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezhttp@0.61.0.0/main.bend as Http
import ezhttp@0.61.0.0/src/http.bend as Msg
import ezhttp@0.61.0.0/src/server.bend as Server
import ../main.bend as T

def pair() -> T.Shape():
  T.record([T.field("a", T.text()), T.field("b", T.whole())])

def one() -> T.Shape():
  T.record.strict([T.field("a", T.text())])

def in.list(+v: T.Of(T.list(T.text()))) -> IO(T.Reply<String>):  # noqa: U001
  IO.pure(T.Reply<String>, T.Ok{"ok"})

def in.map(+v: T.Of(T.map(T.list(T.text())))) -> IO(T.Reply<String>):  # noqa: U001
  IO.pure(T.Reply<String>, T.Ok{"ok"})

def in.pairs(+v: T.Of(T.list(pair()))) -> IO(T.Reply<String>):  # noqa: U001
  IO.pure(T.Reply<String>, T.Ok{"ok"})

def in.pair(+v: T.Of(pair())) -> IO(T.Reply<String>):  # noqa: U001
  IO.pure(T.Reply<String>, T.Ok{"ok"})

def in.strict(+v: T.Of(one())) -> IO(T.Reply<String>):  # noqa: U001
  IO.pure(T.Reply<String>, T.Ok{"ok"})

def in.stricts(+v: T.Of(T.list(one()))) -> IO(T.Reply<String>):  # noqa: U001
  IO.pure(T.Reply<String>, T.Ok{"ok"})

def in.object(+v: T.Of(T.object())) -> IO(T.Reply<String>):  # noqa: U001
  IO.pure(T.Reply<String>, T.Ok{"ok"})

def echo.texts(+v: T.Of(T.list(T.text()))) -> IO(T.Reply<T.Of(T.list(T.text()))>):
  IO.pure(T.Reply<T.Of(T.list(T.text()))>, T.Ok{v})

def echo.words(+v: T.Of(T.map(T.text()))) -> IO(T.Reply<T.Of(T.map(T.text()))>):
  IO.pure(T.Reply<T.Of(T.map(T.text()))>, T.Ok{v})

def echo.rows(+v: T.Of(T.list(pair()))) -> IO(T.Reply<T.Of(T.list(pair()))>):
  IO.pure(T.Reply<T.Of(T.list(pair()))>, T.Ok{v})

def echo.maybes(+v: T.Of(T.list(T.nullable(T.text())))) -> IO(T.Reply<T.Of(T.list(T.nullable(T.text())))>):
  IO.pure(T.Reply<T.Of(T.list(T.nullable(T.text())))>, T.Ok{v})

def echo.holes(+v: T.Of(T.map(T.nullable(pair())))) -> IO(T.Reply<T.Of(T.map(T.nullable(pair())))>):
  IO.pure(T.Reply<T.Of(T.map(T.nullable(pair())))>, T.Ok{v})

def echo.loose(+v: T.Of(T.list(T.any()))) -> IO(T.Reply<T.Of(T.list(T.any()))>):
  IO.pure(T.Reply<T.Of(T.list(T.any()))>, T.Ok{v})

def echo.picks(+v: T.Of(T.list(T.one_of(["a", "b"])))) -> IO(T.Reply<T.Of(T.list(T.one_of(["a", "b"])))>):
  IO.pure(T.Reply<T.Of(T.list(T.one_of(["a", "b"])))>, T.Ok{v})

def in.bad(+v: T.Of(T.list(T.text()))) -> IO(T.Reply<T.Of(T.list(T.one_of(["a", "b"])))>):
  IO.pure(T.Reply<T.Of(T.list(T.one_of(["a", "b"])))>, T.Ok{v})

def box() -> T.Shape():
  T.record([T.field("l", T.list(T.text())), T.field("m", T.map(T.text()))])

def outer() -> T.Shape():
  T.record([T.field("in", box())])

def echo.outer(+v: T.Of(outer())) -> IO(T.Reply<T.Of(outer())>):
  IO.pure(T.Reply<T.Of(outer())>, T.Ok{v})

# records a handler makes by itself, as many as asked
def made(left: Nat, done: List<&2, T.Of(pair())>) -> List<&2, T.Of(pair())>:
  match left:
    case 0n:
      done
    case 1n+less:
      made(less, T.make(pair())("a", "some text", "b", 7) <> done)

def many(+n: U32) -> IO(T.Reply<T.Of(T.list(pair()))>):
  IO.pure(T.Reply<T.Of(T.list(pair()))>, T.Ok{made(U32.to_nat(n), [])})

# the same, as JSON the handler writes by itself
def written(+n: U32) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{Json.print(T.json(T.list(pair()), made(U32.to_nat(n), [])))})

def routes() -> List<&1, T.Route()>:
  [T.post("/list", "list", "In.", [T.body(T.field("v", T.list(T.text())))], T.text(), in.list),
    T.post("/map", "map", "In.", [T.body(T.field("v", T.map(T.list(T.text()))))], T.text(), in.map),
    T.post("/pairs", "pairs", "In.", [T.body(T.field("v", T.list(pair())))], T.text(), in.pairs),
    T.post("/pair", "pair", "In.", [T.body(T.field("v", pair()))], T.text(), in.pair),
    T.post("/strict", "strict", "In.", [T.body(T.field("v", one()))], T.text(), in.strict),
    T.post("/stricts", "stricts", "In.", [T.body(T.field("v", T.list(one())))], T.text(), in.stricts),
    T.post("/object", "object", "In.", [T.body(T.field("v", T.object()))], T.text(), in.object),
    T.post("/echo/texts", "echo_texts", "In.", [T.body(T.field("v", T.list(T.text())))], T.list(T.text()), echo.texts),
    T.post("/echo/words", "echo_words", "In.", [T.body(T.field("v", T.map(T.text())))], T.map(T.text()), echo.words),
    T.post("/echo/rows", "echo_rows", "In.", [T.body(T.field("v", T.list(pair())))], T.list(pair()), echo.rows),
    T.post("/echo/maybes", "echo_maybes", "In.", [T.body(T.field("v", T.list(T.nullable(T.text()))))], T.list(T.nullable(T.text())), echo.maybes),
    T.post("/echo/holes", "echo_holes", "In.", [T.body(T.field("v", T.map(T.nullable(pair()))))], T.map(T.nullable(pair())), echo.holes),
    T.post("/echo/loose", "echo_loose", "In.", [T.body(T.field("v", T.list(T.any())))], T.list(T.any()), echo.loose),
    T.post("/echo/picks", "echo_picks", "In.", [T.body(T.field("v", T.list(T.one_of(["a", "b"]))))], T.list(T.one_of(["a", "b"])), echo.picks),
    T.post("/echo/outer", "echo_outer", "In.", [T.body(T.field("v", outer()))], outer(), echo.outer),
    T.get("/made", "made", "In.", [T.query(T.field("n", T.whole()))], T.list(pair()), many),
    T.get("/written", "written", "In.", [T.query(T.field("n", T.whole()))], T.text(), written),
    T.post("/bad", "bad", "In.", [T.body(T.field("v", T.list(T.text())))], T.list(T.one_of(["a", "b"])),
      in.bad)]

def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve("stack", "1.0.0", routes(), method, target, headers, body),
    Server.server.text)

@unsafe def main() -> IO(Unit):
  Http.http.serve_forever_octets(~Unit, ~handle, Unit{}, "127.0.0.1", 18769, 0, 60000)
