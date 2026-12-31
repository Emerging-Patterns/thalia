# examples/demo: an API with Scalar at /docs and Swagger UI at /swagger. The
# pages and the document are open; to add an item needs the token "open-sesame".
#
#   demo [PORT]    serve on 127.0.0.1:PORT, 8000 when it is absent
import Base
import ezhttp@0.60.0.0/main.bend as Http
import ezhttp@0.60.0.0/src/http.bend as Msg
import ezhttp@0.60.0.0/src/server.bend as Server
import ../../../../main.bend as T
import ../../../thalia-auth/main.bend as Auth
import ../../main.bend as Docs

# an item of the shop
def item() -> T.Shape():
  T.named("Item", T.record([
    T.needed("name", "what it is called", T.text()),
    T.needed("count", "how many there are", T.between(0, 1000)),
    T.field("tags", T.list(T.text())),
    T.field("kind", T.one_of(["tool", "toy"])),
    T.optional("note", "anything else", T.text())]))

# an item with this name, as the shop would have it
def made(name: String, count: U32) -> T.Of(item()):
  T.make(item())("name", name, "count", count, "tags", ["new"], "kind", "toy",
    "note", None{})

# the item of a name, when it is asked for in any way there is
def look(
  +name: String,
  +count: U32,
  +_kind: Maybe<&2, String>,
  +_exact: Bool,
  +_tags: List<&2, String>,
  +_language: String
) -> IO(T.Reply<T.Of(item())>):
  IO.pure(T.Reply<T.Of(item())>, T.Ok{made(name, count)})

# an item as it is added
def add(+name: String, +count: U32) -> IO(T.Reply<T.Of(item())>):
  IO.pure(T.Reply<T.Of(item())>, T.Ok{made(name, count)})

# every route
def routes() -> List<&1, T.Route()>:
  [T.get("/items/{name}", "look", "One item, by its name.",
      [T.path(T.field("name", T.text())),
        T.query(T.or("count", "how many to say there are", T.between(1, 9), 1)),
        T.query(T.optional("kind", "only of this kind",
          T.one_of(["tool", "toy"]))),
        T.query(T.or("exact", "the name letter for letter", T.flag(), False{})),
        T.query(T.or("tag", "tags to look for", T.list(T.text()), [])),
        T.header(T.or("Accept-Language", "", T.text(), "en"))],
      item(), look),
    T.post("/items", "add", "Add an item.",
      [T.body(T.field("name", T.text())),
        T.body(T.needed("count", "at most 1000", T.between(0, 1000)))],
      item(), add)]

# what needs no token
def open() -> List<&2, String>:
  ["GET /openapi.json", "GET /items/anvil"]

# whether a token is good: a program of yours looks it up
def is_good(token: String) -> IO(Bool):
  IO.pure(Bool, String.eq(token, "open-sesame"))

# one request, with the plugins around the routes. thalia-docs is before
# thalia-auth: a browser opens a page without a token
def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve_with([Docs.scalar("/docs"), Docs.swagger("/swagger"), Auth.bearer(open(), is_good),
        Auth.documented(open())], "shop", "1.0.0", routes(), method, target,
      headers, body), Server.server.text)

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
