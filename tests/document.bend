# The documents that tests/document.sh holds against OpenAPI 3.1: run with
# `demo`, `rich` or `auth`, it prints what /openapi.json answers. `demo` is
# examples/demo's, `rich` that of the routes below, which have every kind of
# input and shape, and `auth` theirs as thalia-auth's `documented` has it. No
# handler here is ever asked.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/http.bend as Msg
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../main.bend as T
import ../libs/thalia-auth/main.bend as Auth
import ../examples/demo/main.bend as Demo

# --- shapes ---

# a shape by name, inside another and in inputs
def tag() -> T.Shape():
  T.named("Tag", T.record([T.field("label", T.text())]))

# every shape there is
def item() -> T.Shape():
  T.named("Item", T.record([
    T.field("text", T.text()),
    T.needed("kind", "one of two", T.one_of(["a", "b"])),
    T.field("whole", T.whole()),
    T.field("between", T.between(1, 10)),
    T.field("title", T.text.between(1, 200)),
    T.field("when", T.nullable(T.date_time())),
    T.field("integer", T.integer()),
    T.field("signed", T.integer.between(T.minus(10), T.plus(10))),
    T.field("decimal", T.decimal()),
    T.field("flag", T.flag()),
    T.field("tags", T.list(tag())),
    T.field("nothing", T.nullable(tag())),
    T.field("word", T.nullable(T.text())),
    T.field("object", T.object()),
    T.field("any", T.any()),
    T.optional("optional", "may be missing", T.list(T.list(T.whole()))),
    T.or("or", "has a default", T.between(1, 10), 2),
    T.field("record", T.record([T.field("tag", tag())]))]))

# --- handlers ---

# what every handler here answers
def none(-A: Data) -> IO(T.Reply<A>):
  IO.pure(T.Reply<A>, T.No{404, "not asked"})

# of no inputs
def bare() -> IO(T.Reply<String>):
  none(String)

# of no inputs, whose answer is raw JSON
def lost() -> IO(T.Reply<Value.Json>):
  none(Value.Json)

# of a text in the path
def one(+_id: String) -> IO(T.Reply<T.Of(item())>):
  none(T.Of(item()))

# of a text of a length and a date-time in each place
def worded(
  +_id: String,
  +_short: Maybe<&2, String>,
  +_since: Maybe<&2, String>,
  +_title: String,
  +_when: String
) -> IO(T.Reply<String>):
  none(String)

# of a number in the path
def numbered(+_id: U32) -> IO(T.Reply<String>):
  none(String)

# of each kind of query and header input
def asked(
  +_id: U32,
  +_q: String,
  +_kind: Maybe<&2, String>,
  +_many: List<&2, T.Int()>,
  +_at: T.Decimal(),
  +_on: Bool,
  +_maybe: Maybe<&2, String>,
  +_tag: Value.Json
) -> IO(T.Reply<List<&2, T.Of(item())>>):
  none(List<&2, T.Of(item())>)

# of headers
def heard(
  +_key: String,
  +_accept: String,
  +_size: U32,
  +_low: T.Int(),
  +_list: List<&2, String>
) -> IO(T.Reply<Bool>):
  none(Bool)

# of a body with every kind of scalar
def scalars(
  +_text: String,
  +_kind: String,
  +_whole: U32,
  +_between: U32,
  +_integer: T.Int(),
  +_signed: T.Int(),
  +_decimal: T.Decimal(),
  +_flag: Bool
) -> IO(T.Reply<T.Of(item())>):
  none(T.Of(item()))

# of a body with every other shape
def nested(
  +_tags: List<&2, T.Of(tag())>,
  +_nothing: Maybe<&2, T.Of(tag())>,
  +_object: Value.Json,
  +_any: Value.Json,
  +_optional: Maybe<&2, T.Of(tag())>,
  +_or: List<&2, U32>
) -> IO(T.Reply<T.Of(item())>):
  none(T.Of(item()))

# --- the routes ---

# a path with inputs under two names, statuses with and without a body, and a
# name for programs twice and none
def in_path() -> List<&1, T.Route()>:
  [T.get("/health", "health", "", [], T.text(), bare),
    T.get("/items/{id}", "item", "One item.",
      [T.path(T.needed("id", "which one", T.text()))], item(), one),
    T.route("DELETE", "/items/{number}", "item", "",
      [T.path(T.field("number", T.whole()))], 204, T.text(), numbered),
    T.route("PUT", "/items/{number}", "", "",
      [T.path(T.field("number", T.between(1, 10)))], 205, T.text(), numbered),
    T.route("PATCH", "/items/{number}", "patched", "",
      [T.path(T.field("number", T.whole()))], 304, T.text(), numbered)]

# each kind of query and header input
def beside() -> List<&1, T.Route()>:
  [T.get("/search/{id}", "search", "Items that fit.",
      [T.path(T.field("id", T.whole())),
        T.query(T.needed("q", "what for", T.text())),
        T.query(T.optional("kind", "", T.one_of(["a", "b"]))),
        T.query(T.or("many", "", T.list(T.integer()), [T.minus(1), T.plus(2)])),
        T.query(T.or("at", "", T.decimal(), T.digits("12.40"))),
        T.query(T.or("on", "", T.flag(), True{})),
        T.query(T.field("maybe", T.nullable(T.text()))),
        T.query(T.or("tag", "", T.any(), Json.null()))],
      T.list(item()), asked),
    T.get("/heard", "heard", "",
      [T.header(T.field("X-Key", T.text())),
        T.header(T.or("Accept", "", T.text(), "application/json")),
        T.header(T.needed("X-Size", "", T.between(0, 100))),
        T.header(T.field("X-Low", T.integer.between(T.minus(5), T.plus(5)))),
        T.header(T.field("X-List", T.list(T.text())))],
      T.flag(), heard)]

# one cookie of each kind
def jarred(
  +_session: String,
  +_theme: Maybe<&2, String>,
  +_seen: List<&2, U32>
) -> IO(T.Reply<Bool>):
  none(Bool)

# the cookie inputs
def jar() -> List<&1, T.Route()>:
  [T.get("/jar", "jar", "",
      [T.cookie(T.field("__Host-session", T.text())),
        T.cookie(T.optional("theme", "kept", T.text())),
        T.cookie(T.or("seen", "", T.list(T.whole()), []))],
      T.flag(), jarred)]

# own statuses that are also what refuses a request: thalia's 422, and the 401
# of thalia-auth
def refusing() -> List<&1, T.Route()>:
  [T.post("/worded/{id}", "worded", "",
      [T.path(T.field("id", T.text.between(3, 8))),
        T.query(T.optional("short", "", T.text.between(0, 5))),
        T.query(T.optional("since", "", T.date_time())),
        T.body(T.field("title", T.text.between(1, 200))),
        T.body(T.or("when", "", T.date_time(), "2026-12-30T18:00:00Z"))],
      T.text(), worded),
    T.route("GET", "/taken/{id}", "taken", "",
      [T.path(T.field("id", T.text()))], 422, item(), one),
    T.route("GET", "/denied", "denied", "", [], 401, T.text(), bare),
    T.refuses([(404, "No such item."), (409, "The name is taken.")],
      T.get("/told/{id}", "told", "", [T.path(T.field("id", T.text()))],
        item(), one))]

# every shape in a body
def in_body() -> List<&1, T.Route()>:
  [T.route("POST", "/items", "made", "A new item.",
      [T.body(T.field("text", T.text())),
        T.body(T.needed("kind", "", T.one_of(["a", "b"]))),
        T.body(T.field("whole", T.whole())),
        T.body(T.field("between", T.between(1, 10))),
        T.body(T.field("integer", T.integer())),
        T.body(T.field("signed", T.integer.between(T.minus(9), T.minus(1)))),
        T.body(T.field("decimal", T.decimal())),
        T.body(T.field("flag", T.flag()))],
      201, item(), scalars),
    T.route("POST", "/nested", "nested", "",
      [T.body(T.field("tags", T.list(tag()))),
        T.body(T.field("nothing", T.nullable(tag()))),
        T.body(T.field("object", T.object())),
        T.body(T.field("any", T.any())),
        T.body(T.optional("optional", "", tag())),
        T.body(T.or("or", "", T.list(T.whole()), [1, 2]))],
      201, item(), nested)]

# every other method, and routes that have no place in a document
def others() -> List<&1, T.Route()>:
  [T.route("OPTIONS", "/items", "options", "", [], 599, T.object(), lost),
    T.route("TRACE", "/items", "trace", "", [], 200, T.any(), lost),
    T.route("HEAD", "/items", "head", "", [], 200, T.text(), bare),
    T.route("OPTIONS", "*", "star", "", [], 200, T.text(), bare)]

# all of them
def routes() -> List<&1, T.Route()>:
  List.append(&1, T.Route(), in_path(),
    List.append(&1, T.Route(), beside(),
      List.append(&1, T.Route(), in_body(),
        List.append(&1, T.Route(), refusing(),
          List.append(&1, T.Route(), jar(), others())))))

# --- the documents ---

# the request for the document
def target() -> String:
  "/openapi.json"

# what /openapi.json answers for the one that is asked for
def document(+which: String) -> IO(Msg.Reply):
  Bool.pick(IO(Msg.Reply), String.eq(which, "demo"),
    T.serve("demo", "1.0.0", Demo.routes(), "GET", target(), [],
      Bytes.from_string("")),
    T.serve_with(
      Bool.pick(List<&1, T.Plugin()>, String.eq(which, "auth"),
        [Auth.documented(["/health"])], []),
      "rich", "1.0.0", routes(), "GET", target(), [], Bytes.from_string("")))

# the body of a reply
def written(reply: Msg.Reply) -> IO(Unit):
  match reply:
    case Msg.Torn{why}:
      IO.print(why)
    case Msg.Reply{_, _, body}:
      IO.print(body)

# print the document that the arguments name
def asked_for(args: List<String>) -> IO(Unit):
  match args:
    case _prog <> which <> _more:
      IO.bind(Msg.Reply, Unit, document(which), written)
    case _:
      IO.print("demo, rich or auth")

# print the document that is asked for
def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), asked_for)
