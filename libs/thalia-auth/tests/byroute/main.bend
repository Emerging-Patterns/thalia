# the app that tests/byroute.sh asks: routes opened by their ids, among them
# ones that a path written otherwise, or another route's pattern, could reach
#
#   byroute PORT
import Base
import ezhttp@0.61.0.0/main.bend as Http
import ezhttp@0.61.0.0/src/http.bend as Msg
import ezhttp@0.61.0.0/src/server.bend as Server
import ../../../../main.bend as T
import ../../main.bend as Auth

# the name of a route, as its answer
def says(name: String) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{name})

# the answer of a removal
def gone() -> IO(T.Reply<Unit>):
  IO.pure(T.Reply<Unit>, T.Ok{Unit{}})

# the items, in a group. /items/export is closed and listed before the route of
# one item
def items() -> List<&1, T.Route()>:
  T.tagged("Items",
    [T.get("/items", "list_items", "The items.", [], T.text(),
        says("list_items")),
      T.post("/items", "add_item", "One more.", [], T.text(), says("add_item")),
      T.get("/items/export", "export", "All of them.", [], T.text(),
        says("export")),
      T.get("/items/{id}", "show_item", "One.",
        [T.path(T.field("id", T.text()))], T.text(), _id => says("show_item")),
      T.delete("/items/{id}", "drop_item", "One less.",
        [T.path(T.field("id", T.text()))], _id => gone())])

# routes in a group in a group: one closed, one listed, and a twin of a route
# outside them
def inner() -> List<&1, T.Route()>:
  T.tagged("Outer",
    T.tagged("Inner",
      [T.get("/admin", "admin", "Closed.", [], T.text(), says("admin")),
        T.get("/deep", "deep", "Listed.", [], T.text(), says("deep")),
        T.get("/one", "twin", "A twin.", [], T.text(), says("one"))]))

# every route. /{page} takes any one part, the document's path among them; two
# routes have the id "twin"
def routes() -> List<&1, T.Route()>:
  List.concat(&1, T.Route(), [items(), inner(),
      [T.get("/two", "twin", "The other.", [], T.text(), says("two")),
        T.get("/{page}", "page", "A page.",
          [T.path(T.field("page", T.text()))], T.text(), _page => says("page"))]])

# what is read without a token: these routes, one id that two have and one that
# none has
def open() -> List<&2, String>:
  ["list_items", "show_item", "deep", "page", "twin", "admn"]

# the one good token
def is_good(token: String) -> IO(Bool):
  IO.pure(Bool, String.eq(token, "open-sesame"))

# one request
def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve_with([Auth.bearer_for(T.asked(routes()), open(), ["/openapi.json"],
          is_good), Auth.documented_for(T.asked(routes()), open())], "byroute",
      "1.0.0", routes(), method, target, headers, body), Server.server.text)

# the port given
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
