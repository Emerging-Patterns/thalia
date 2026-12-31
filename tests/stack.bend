# A server for tests/stack.sh: bodies and answers of many items, to see that a
# JavaScript build lives through them on the stack it is given.
import Base
import ezhttp@0.60.0.0/main.bend as Http
import ezhttp@0.60.0.0/src/http.bend as Msg
import ezhttp@0.60.0.0/src/server.bend as Server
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

def routes() -> List<&1, T.Route()>:
  [T.post("/list", "list", "In.", [T.body(T.field("v", T.list(T.text())))], T.text(), in.list),
    T.post("/map", "map", "In.", [T.body(T.field("v", T.map(T.list(T.text()))))], T.text(), in.map),
    T.post("/pairs", "pairs", "In.", [T.body(T.field("v", T.list(pair())))], T.text(), in.pairs),
    T.post("/pair", "pair", "In.", [T.body(T.field("v", pair()))], T.text(), in.pair),
    T.post("/strict", "strict", "In.", [T.body(T.field("v", one()))], T.text(), in.strict),
    T.post("/stricts", "stricts", "In.", [T.body(T.field("v", T.list(one())))], T.text(), in.stricts),
    T.post("/object", "object", "In.", [T.body(T.field("v", T.object()))], T.text(), in.object)]

def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve("stack", "1.0.0", routes(), method, target, headers, body),
    Server.server.text)

@unsafe def main() -> IO(Unit):
  Http.http.serve_forever_octets(~Unit, ~handle, Unit{}, "127.0.0.1", 18769, 0, 60000)
