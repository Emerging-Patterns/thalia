# thalia-docs

A plugin for [thalia](https://github.com/Emerging-Patterns/thalia) that serves a page where a person reads an API's endpoints and tries them, from the API's own `/openapi.json`.

The page is one file of about 15 KB. It loads nothing: it works offline, and no other host learns that it was opened.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Under construction.

### With ez

Start a project with [`ez`](https://github.com/Emerging-Patterns/ez), and add thalia, thalia-docs and [ezhttp](https://github.com/Emerging-Patterns/ezhttp), the server in the example:

```bash
git init myapp && cd myapp
ez init myapp
git add -A
ez add Emerging-Patterns/thalia
ez add Emerging-Patterns/thalia --package thalia-docs
ez add ezhttp@0.60.0.0
```

For each package `ez add` prints the line that imports it, `import 0x<hash>/main.bend as Main`. The hash is that of the version you added, so there is no name that stays the same: copy the line, and give it your own name after `as`. `ez lock --upgrade` rewrites these lines when you move to a newer version.

## Usage

Put this in `main.bend`, with the lines `ez add` printed in place of those with `0x...`:

```bend
import Base
import ezhttp@0.60.0.0/main.bend as Http
import ezhttp@0.60.0.0/src/http.bend as Msg
import ezhttp@0.60.0.0/src/server.bend as Server
import 0x.../main.bend as T  # the line ez add printed for thalia
import 0x.../main.bend as Docs  # the line ez add printed for thalia-docs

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
    T.serve_with([Docs.page("/docs")],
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

A `GET` of `/docs` gets the page. Every other request is answered as before. List it before [thalia-auth](../thalia-auth/), so that the page opens without a token. See [examples/demo/main.bend](examples/demo/main.bend) for a whole server.

## Changing the page

The page is [page/page.html](page/page.html). After a change, run `python3 page/generate.py`, which writes `src/page.bend` with the text and the hashes of its policy.
