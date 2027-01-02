# thalia-auth

A plugin for [thalia](https://github.com/Emerging-Patterns/thalia) that asks for a bearer token ([RFC 6750](https://www.rfc-editor.org/rfc/rfc6750)) before any route answers.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run), beside [thalia](https://github.com/Emerging-Patterns/thalia#install):

<!-- x-release-please-start-version -->
```bend
import thalia-plugin-auth@0.18.0.0/main.bend as Auth
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/thalia-plugin-auth@0.18.0.0>.
<!-- x-release-please-end -->

### With ez

Start a project with [`ez`](https://github.com/Emerging-Patterns/ez), and add thalia, thalia-auth and [ezhttp](https://github.com/Emerging-Patterns/ezhttp), the server in the example:

```bash
git init myapp && cd myapp
ez init myapp
git add -A
ez add Emerging-Patterns/thalia
ez add Emerging-Patterns/thalia --package thalia-auth
ez add ezhttp@0.62.0.0
```

## Usage

Put this in `main.bend`, with your own import lines in place of those with `0x...`:

```bend
import Base
import ezhttp@0.62.0.0/main.bend as Http
import ezhttp@0.62.0.0/src/http.bend as Msg
import ezhttp@0.62.0.0/src/server.bend as Server
import 0x.../main.bend as T  # your line for thalia
import 0x.../main.bend as Auth  # your line for thalia-auth

# the items there are
def items() -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{"an item"})

# one item more, which needs a token
def add() -> IO(T.Reply<Bool>):
  IO.pure(T.Reply<Bool>, T.Ok{True{}})

# whether a token is good, by whatever your program knows
def is_good(token: String) -> IO(Bool):
  IO.pure(Bool, String.eq(token, "open-sesame"))

# what needs no token
def open() -> List<&2, String>:
  ["GET /items", "GET /openapi.json"]

# every route
def routes() -> List<&1, T.Route()>:
  [T.get("/items", "items", "The items.", [], T.text(), items()),
    T.post("/items", "add", "One more item.", [], T.flag(), add())]

# one request, from ezhttp's server
def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve_with([Auth.bearer(open(), is_good), Auth.documented(open())],
      "demo", "1.0", routes(), method, target, headers, body),
    Server.server.text)

# serve on 127.0.0.1:8000 until stopped
@unsafe def main() -> IO(Unit):
  Http.http.serve_forever_octets(~Unit, ~handle, Unit{}, "127.0.0.1", 8000, 0,
    60000)
```

```bash
git add -A
ez lock
ez build
./bin/myapp.out
```

Without ez, run it with `bend main.bend`.

Every request needs a token but those the list opens. A request without a good one gets a 401 and no route is asked.

- `"GET /items"` opens that method of that path: anyone may read `/items`, while `POST /items` and `DELETE /items` need a token. `GET` opens `HEAD` too, which thalia answers as `GET`.
- `"/health"`, an entry without a method, **opens every method** of the path.
- Methods are compared letter for letter, so `"get /items"` opens nothing that a client sends as `GET`.
- A malformed entry, such as `"GET  /items"` with two blanks or `"GET items"`, opens nothing.

To open routes by their ids, such as `"show_item"` of `/items/{id}`, rather than by their paths, use `bearer_for` and `documented_for`: see [open by route](docs/reference.md#open-by-route).

`documented` has `/openapi.json` say which operations need the token (`components.securitySchemes.HTTPBearer`, and `security` on each), so that a generated client sends one and a docs page has a field for it. Give it the same list as `bearer`.

See [examples/demo/main.bend](examples/demo/main.bend) for a whole server.
