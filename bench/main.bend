# bench: the JSON routes of the web-frameworks benchmark, declared. What the
# benchmark wants refused beyond that (another content type, a query that no
# input is for) is refused before they are asked.
import Base
import bend-kit-time@0.6.2.0/time.bend as Time
import ezhttp@0.60.0.0/main.bend as Http
import ezhttp@0.60.0.0/src/http.bend as Msg
import ezhttp@0.60.0.0/src/server.bend as Server
import ../main.bend as T

# --- the handlers ---

# whether every character of a text fits
def web.all(~fits: Char -> Bool, text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{char, more}:
      Bool.and(fits(char), web.all(~fits, more))

# whether a text is eight characters that fit
def web.eight(~fits: Char -> Bool, +text: String) -> Bool:
  Bool.and(Nat.is_eq(String.length(text), 8n), web.all(~fits, text))

# an answer when it holds, else 400
def web.when(-A: Data, value: A, holds: Bool) -> IO(T.Reply<A>):
  match holds:
    case False{}:
      IO.pure(T.Reply<A>, T.No{400, "not what the route is for"})
    case True{}:
      IO.pure(T.Reply<A>, T.Ok{value})

# who has an id
def web.User() -> T.Shape():
  T.named("User", T.record([T.field("id", T.text())]))

# the id in the path
def web.user(+id: String) -> IO(T.Reply<T.Of(web.User())>):
  web.when(T.Of(web.User()), T.make(web.User())("id", id),
    web.eight(~Char.is_digit, id))

# an object with the seed
def web.Seed() -> T.Shape():
  T.named("Seed", T.record([T.field("seed", T.text())]))

# the seed a hundred times
def web.seeds(+seed: String) -> IO(T.Reply<List<&2, T.Of(web.Seed())>>):
  web.when(List<&2, T.Of(web.Seed())>,
    List.replicate(T.Of(web.Seed()), 100n, T.make(web.Seed())("seed", seed)),
    web.eight(~Char.is_lower, seed))

# an item of the body
def web.Item() -> T.Shape():
  T.named("Item", T.record([
    T.field("id", T.between(0, 1000000)),
    T.optional("name", "", T.text()),
    T.optional("active", "", T.flag()),
    T.optional("tags", "", T.list(T.text())),
    T.optional("profile", "", T.record([
      T.field("score", T.whole()),
      T.optional("note", "", T.text())]))]))

# how many items there are and the sum of their ids
def web.Sum() -> T.Shape():
  T.named("Sum", T.record([
    T.field("count", T.whole()),
    T.field("checksum", T.whole())]))

# the sum of the items' ids
def web.sum(items: List<&2, T.Of(web.Item())>, +sum: U32) -> U32:
  match items:
    case []:
      sum
    case (id, _others) <> more:
      web.sum(more, U32.add(sum, id))

# the sum of a hundred items
def web.summed(
  +items: List<&2, T.Of(web.Item())>
) -> IO(T.Reply<T.Of(web.Sum())>):
  web.when(T.Of(web.Sum()),
    T.make(web.Sum())("count", 100, "checksum", web.sum(items, 0)),
    Nat.is_eq(List.length(&2, T.Of(web.Item()), items), 100n))

# --- the routes ---

# every route
def web.routes() -> List<&1, T.Route()>:
  [T.get("/user/{id}", "user", "", [T.path(T.field("id", T.text()))],
      web.User(), web.user),
    T.get("/serialization", "serialization", "",
      [T.query(T.field("seed", T.text()))],
      T.list(web.Seed()), web.seeds),
    T.post("/deserialization", "deserialization", "",
      [T.body(T.field("items", T.list(web.Item())))],
      web.Sum(), web.summed)]

# whether a media type is JSON's
def web.is_json(+media: String) -> Bool:
  Bool.or(String.eq(media, "application/json"),
    Bool.or(String.ends_with(media, "+json"),
      Bool.or(String.eq(media, "text/x-json"),
        String.eq(media, "application/jsonrequest"))))

# the media type of a request's content type
def web.media(parts: List<&2, String>) -> String:
  match parts:
    case []:
      ""
    case media <> _more:
      String.to_lower(String.trim(media))

# the benchmark has two more media types read as JSON than thalia has (a page
# can send neither elsewhere without asking first): thalia is shown JSON's
def web.label(+media: String, value: String) -> String:
  Bool.pick(String,
    Bool.or(String.eq(media, "text/x-json"),
      String.eq(media, "application/jsonrequest")),
    "application/json", value)

# the headers of a request with a body as thalia is given them
def web.labelled(headers: List<&2, Msg.Header>) -> List<&2, Msg.Header>:
  match headers:
    case []:
      []
    case Msg.H{+name, +value} <> more:
      Msg.H{name, Bool.pick(String,
        String.eq(String.to_lower(name), "content-type"),
        web.label(web.media(String.split(value, ';')), value), value)}
        <> web.labelled(more)

# the reply of the routes unless a request is refused before
def web.unless(
  refused: Bool,
  status: U32,
  ask: Unit -> IO(Msg.Reply)
) -> IO(Msg.Reply):
  match refused:
    case True{}:
      IO.pure(Msg.Reply, Msg.Reply{status, [], ""})
    case False{}:
      ask(Unit{})

# the reply to a request, by its method and the parts of its path
def web.route(
  asked: List<&2, String>,
  +query: String,
  headers: List<&2, Msg.Header>,
  ask: Unit -> IO(Msg.Reply)
) -> IO(Msg.Reply):
  match asked:
    case "GET" <> "" <> "" <> []:
      IO.pure(Msg.Reply, Msg.Reply{200, [], ""})
    case "POST" <> "" <> "user" <> []:
      IO.pure(Msg.Reply, Msg.Reply{200, [], ""})
    case "GET" <> "" <> "serialization" <> []:
      web.unless(String.contains(query, "&"), 400, ask)
    case "POST" <> "" <> "deserialization" <> []:
      web.unless(Bool.not(web.is_json(web.media(
          String.split(Msg.headers.find(headers, "content-type"), ';')))), 415,
        _u => web.unless(Bool.not(String.is_empty(query)), 400, ask))
    case _:
      ask(Unit{})

# --- the server ---

# 400 for 422
def web.status(status: U32) -> U32:
  match status:
    case 422:
      400
    case _:
      status

# a reply as the server sends it, with the time
def web.sent(now: Time.Instant, reply: Msg.Reply) -> Server.Answer:
  match reply:
    case Msg.Reply{status, headers, body}:
      Http.text_reply(web.status(status),
        Msg.H{"Date", Maybe.default(&2, String, Time.http_date(now), "")}
          <> headers,
        body)
    case _:
      Http.text_reply(500, [], "")

# one request
def web.handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{+method, +target, +headers, body} = req
  do IO<Server.Answer>:
    reply : Msg.Reply <- web.route(
      method <> String.split(Http.target_path(target), '/'),
      Http.target_query(target), headers,
      _u => T.serve("bench", "1.0", web.routes(), method, target,
        web.labelled(headers), body))
    now : Time.Instant <- Time.now()
    return web.sent(now, reply)

# serve on port 3000 until stopped
@unsafe def main() -> IO(Unit):
  Http.http.serve_forever_octets(~Unit, ~web.handle, Unit{}, "0.0.0.0", 3000, 0,
    60000)
