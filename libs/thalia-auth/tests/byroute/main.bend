# the app that tests/byroute.sh asks: routes opened by their ids, among them
# ones that a path written otherwise, or another route's pattern, could reach.
# Each handler writes "ran NAME", and each reply says in `x-asked` which route
# the plugin was told of
#
#   byroute PORT HOW WITH
#
# HOW is plain, kept (the document made once), errors (the app's own error
# shape) or errors-kept. WITH is all (there is a route /{page}, and the document
# is read without a token), pages (no such route; the docs pages and the
# document are), or closed (the same, the document not)
import Base
import ezhttp@0.62.0.0/main.bend as Http
import ezhttp@0.62.0.0/src/http.bend as Msg
import ezhttp@0.62.0.0/src/server.bend as Server
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../../../../main.bend as T
import ../../../thalia-docs/main.bend as Docs
import ../../main.bend as Auth

# the name of a route, as its answer
def says(+name: String) -> IO(T.Reply<String>):
  IO.bind(Unit, T.Reply<String>, IO.print("ran " ++ name),
    _u => IO.pure(T.Reply<String>, T.Ok{name}))

# the answer of a removal
def gone() -> IO(T.Reply<Unit>):
  IO.bind(Unit, T.Reply<Unit>, IO.print("ran drop_item"),
    _u => IO.pure(T.Reply<Unit>, T.Ok{Unit{}}))

# who asks, by a header
def user(name: String) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{name})

# a need of its own, with its own 401
def signed_in() -> T.Needs<String>:
  T.Needs{[T.header(T.field("X-User", T.text()))], (401, "Not signed in."), [],
    name => user(name)}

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

# the last routes: two that need a user, one listed and one not, one of the
# method OPTIONS, and the other twin
def rest() -> List<&1, T.Route()>:
  [T.route_for(String, signed_in(), "GET", "/me", "me", "Who asks.", [], 200,
      T.text(), _who => says("me")),
    T.route_for(String, signed_in(), "GET", "/them", "them", "Closed too.", [],
      200, T.text(), _who => says("them")),
    T.route("OPTIONS", "/opt", "opt", "Its options.", [], 200, T.text(),
      says("opt")),
    T.route("OPTIONS", "/shut", "shut", "Not listed.", [], 200, T.text(),
      says("shut")),
    T.get("/two", "twin", "The other.", [], T.text(), says("two"))]

# the route of any one part, when there is one
def caught(all: Bool) -> List<&1, T.Route()>:
  match all:
    case True{}:
      [T.get("/{page}", "page", "A page.",
          [T.path(T.field("page", T.text()))], T.text(), _page => says("page"))]
    case False{}:
      []

# every route. /{page} takes any one part, the document's path among them; two
# routes have the id "twin"
def routes(with: String) -> List<&1, T.Route()>:
  List.concat(&1, T.Route(), [items(), inner(), rest(),
      caught(String.eq(with, "all"))])

# what is read without a token: these routes, one id that two have and one that
# none has
def open() -> List<&2, String>:
  ["list_items", "show_item", "deep", "me", "opt", "page", "twin", "admn"]

# what is read without one where no route answers
def pages(+with: String) -> List<&2, String>:
  Bool.pick(List<&2, String>, String.eq(with, "all"), ["/openapi.json"],
    Bool.pick(List<&2, String>, String.eq(with, "pages"),
      ["/docs", "/swagger", "/openapi.json"], ["/docs", "/swagger"]))

# the one good token
def is_good(token: String) -> IO(Bool):
  IO.pure(Bool, String.eq(token, "open-sesame"))

# what was said of a route, as a header's value: "-" for none, else "=" and
# the id
def shown(said: List<&2, Maybe<&2, String>>) -> String:
  match said:
    case Con{Some{id}, _}:
      "=" ++ id
    case _:
      "-"

# a reply with what was said of the request's route
def marked(mark: String, reply: Msg.Reply) -> Msg.Reply:
  match reply:
    case Msg.Reply{status, headers, body}:
      Msg.Reply{status, Msg.H{"x-asked", mark} <> headers, body}
    case Msg.Torn{why}:
      Msg.Torn{why}

# the reply to this request with what was said of its route
def asking(
  with: String,
  request: Msg.Request,
  answer: Unit -> IO(Msg.Reply)
) -> IO(Msg.Reply):
  match request:
    case Msg.Bad{_}:
      answer(Unit{})
    case Msg.Request{method, target, _, _}:
      IO.bind(Msg.Reply, Msg.Reply, answer(Unit{}),
        reply => IO.pure(Msg.Reply, marked(shown(T.asked(routes(with))(
          [(method, target)])), reply)))

# a plugin that puts that on every reply
def telling(with: String) -> T.Plugin():
  request => answer => asking(with, request, answer)

# the plugins, the token's before those that answer in a route's place
def plugins(+with: String, made: Msg.Reply) -> List<&1, T.Plugin()>:
  [telling(with),
    Auth.bearer_for(T.asked(routes(with)), open(), pages(with), is_good),
    Docs.scalar("/docs"), Docs.swagger("/swagger"), Docs.document(made),
    Auth.documented_for(T.asked(routes(with)), open())]

# an error of the app's: its status
def told(+status: U32, +_why: T.Why) -> U32:
  status

# the reply, with errors of thalia's or of the app's own
def answered(
  own: Bool,
  +with: String,
  made: Msg.Reply,
  method: String,
  target: String,
  headers: List<&2, Msg.Header>,
  body: Bytes.Bytes
) -> IO(Msg.Reply):
  match own:
    case True{}:
      T.serve_errors(T.errors(T.whole(), told), plugins(with, made), "byroute",
        "1.0.0", routes(with))(method, target, headers, body)
    case False{}:
      T.serve_with(plugins(with, made), "byroute", "1.0.0", routes(with),
        method, target, headers, body)

# what a server is given
type State is Data:
  State{own: Bool, with: String, made: Msg.Reply}

# one request
def handle(state: State, req: Server.Raw) -> IO(Server.Answer):
  State{own, with, made} = state
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    answered(own, with, made, method, target, headers, body),
    Server.server.text)

# the state, the document made when HOW says to keep it
def made(+how: String, +with: String) -> IO(State):
  match how:
    case "kept":
      IO.bind(Msg.Reply, State,
        Docs.prepared(T.serve_with(
          [Auth.documented_for(T.asked(routes(with)), open())], "byroute",
          "1.0.0", routes(with))),
        reply => IO.pure(State, State{False{}, with, reply}))
    case "errors-kept":
      IO.bind(Msg.Reply, State,
        Docs.prepared.errors(T.serve_errors(T.errors(T.whole(), told),
          [Auth.documented_for(T.asked(routes(with)), open())], "byroute",
          "1.0.0", routes(with))),
        reply => IO.pure(State, State{True{}, with, reply}))
    case _:
      IO.pure(State, State{String.eq(how, "errors"), with,
        Msg.Torn{"nothing is kept"}})

# serve until stopped
def served(port: U32, state: State) -> IO(Unit):
  Http.http.serve_forever_octets(~State, ~handle, state, "127.0.0.1", port, 0,
    60000)

# the port, how and with what, from the arguments
@unsafe def run(args: List<String>) -> IO(Unit):
  match args:
    case _prog <> port <> how <> with <> _more:
      IO.bind(State, Unit, made(how, with),
        state => served(Maybe.default(&2, U32, U32.read(port), 8000), state))
    case _:
      IO.print("usage: byroute PORT HOW WITH")

# start
@unsafe def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), run)
