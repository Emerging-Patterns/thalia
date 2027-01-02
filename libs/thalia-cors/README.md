# thalia-cors

A plugin for [thalia](https://github.com/Emerging-Patterns/thalia) that lets pages of other origins ask an API, by the [Fetch standard's CORS protocol](https://fetch.spec.whatwg.org/#cors-protocol).

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run), beside [thalia](https://github.com/Emerging-Patterns/thalia#install):

<!-- x-release-please-start-version -->
```bend
import thalia-plugin-cors@0.21.0.0/main.bend as Cors
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/thalia-plugin-cors@0.21.0.0>.
<!-- x-release-please-end -->

### With ez

Start a project with [`ez`](https://github.com/Emerging-Patterns/ez), and add thalia, thalia-cors and [ezhttp](https://github.com/Emerging-Patterns/ezhttp), the server in the example:

```bash
git init myapp && cd myapp
ez init myapp
git add -A
ez add Emerging-Patterns/thalia
ez add Emerging-Patterns/thalia --package thalia-cors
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
import 0x.../main.bend as Cors  # your line for thalia-cors

# the items there are
def items() -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{"an item"})

# who may ask
def cfg() -> Cors.Cfg():
  Cors.allow(["https://app.example"])

# every route
def routes() -> List<&1, T.Route()>:
  [T.get("/items", "items", "The items.", [], T.text(), items())]

# one request, from ezhttp's server
def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve_with([Cors.plugin(cfg())],
      "demo", "1.0", routes(), method, target, headers, body),
    Server.server.text)

# serve on 127.0.0.1:8000 until stopped, a body of over 1000000 octets refused
@unsafe def main() -> IO(Unit):
  Http.http.serve_forever_octets_adorned(~Unit, ~handle, ~Cors.adorn(cfg()),
    Unit{}, "127.0.0.1", 8000, 0, 60000, 1000000)
```

```bash
git add -A
ez lock
ez build
./bin/myapp.out
```

Without ez, run it with `bend main.bend`.

A browser's preflight is answered by the plugin, and no route is asked. Any other request is answered as before, with the headers of the protocol when its origin is allowed.

ezhttp's server writes some replies itself (400, 408, 413, 431), which no plugin sees. `~Cors.adorn(cfg())` gives them the same headers, so that a page can read those errors too.

See [examples/demo/main.bend](examples/demo/main.bend) for a whole server.
