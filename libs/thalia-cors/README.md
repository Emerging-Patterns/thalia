# thalia-cors

A plugin for [thalia](https://github.com/Emerging-Patterns/thalia) that lets pages of other origins ask an API, by the [Fetch standard's CORS protocol](https://fetch.spec.whatwg.org/#cors-protocol).

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Under construction.

### With ez

Start a project with [`ez`](https://github.com/Emerging-Patterns/ez), and add thalia, thalia-cors and [ezhttp](https://github.com/Emerging-Patterns/ezhttp), the server in the example:

```bash
git init myapp && cd myapp
ez init myapp
git add -A
ez add Emerging-Patterns/thalia
ez add Emerging-Patterns/thalia --package thalia-cors
ez add ezhttp@0.54.0.0
```

For each package `ez add` prints the line that imports it, `import 0x<hash>/main.bend as Main`. The hash is that of the version you added, so there is no name that stays the same: copy the line, and give it your own name after `as`. `ez lock --upgrade` rewrites these lines when you move to a newer version.

## Usage

Put this in `main.bend`, with the lines `ez add` printed in place of those with `0x...`:

```bend
import Base
import ezhttp@0.54.0.0/main.bend as Http
import ezhttp@0.54.0.0/src/http.bend as Msg
import ezhttp@0.54.0.0/src/server.bend as Server
import 0x.../main.bend as T  # the line ez add printed for thalia
import 0x.../main.bend as Cors  # the line ez add printed for thalia-cors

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

A browser's preflight is answered by the plugin, and no route is asked. Any other request is answered as before, with the headers of the protocol when its origin is allowed.

ezhttp's server writes some replies itself (400, 408, 413, 431), which no plugin sees. `~Cors.adorn(cfg())` gives them the same headers, so that a page can read those errors too.

See [examples/demo/main.bend](examples/demo/main.bend) for a whole server.
