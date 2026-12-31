# thalia-log

A plugin for [thalia](https://github.com/Emerging-Patterns/thalia) that writes a line to stdout for each request answered: the method, the path, the status and the milliseconds it took.

```
GET /greet/bend 200 3ms
```

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Under construction.

### With ez

Start a project with [`ez`](https://github.com/Emerging-Patterns/ez), and add thalia, thalia-log and [ezhttp](https://github.com/Emerging-Patterns/ezhttp), the server in the example:

```bash
git init myapp && cd myapp
ez init myapp
git add -A
ez add Emerging-Patterns/thalia
ez add Emerging-Patterns/thalia --package thalia-log
ez add ezhttp@0.51.0.0
```

For each package `ez add` prints the line that imports it, `import 0x<hash>/main.bend as Main`. The hash is that of the version you added, so there is no name that stays the same: copy the line, and give it your own name after `as`. `ez lock --upgrade` rewrites these lines when you move to a newer version.

## Usage

Put this in `main.bend`, with the lines `ez add` printed in place of those with `0x...`:

```bend
import Base
import ezhttp@0.51.0.0/main.bend as Http
import ezhttp@0.51.0.0/src/http.bend as Msg
import ezhttp@0.51.0.0/src/server.bend as Server
import 0x.../main.bend as T  # the line ez add printed for thalia
import 0x.../main.bend as Log  # the line ez add printed for thalia-log

# the items there are
def items() -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{"an item"})

# every route
def routes() -> List<&1, T.Route()>:
  [T.get("/items", "items", "The items.", [], T.text(), items())]

# one request, from ezhttp's server
def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve_with([Log.requests()],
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

List it first, so that a request that another plugin answers is logged too. See [examples/demo/main.bend](examples/demo/main.bend) for a whole server.
