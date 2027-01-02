# thalia-docs

Plugins for [thalia](https://github.com/Emerging-Patterns/thalia) that serve [Scalar](https://github.com/scalar/scalar) or [Swagger UI](https://github.com/swagger-api/swagger-ui), where a person reads an API's endpoints and tries them, from the API's own `/openapi.json`.

Each page is a few lines of HTML. The browser loads Scalar or Swagger UI from [jsDelivr](https://www.jsdelivr.com/), at one version, and runs it only if its hash is the one written in the page. So opening a page tells jsDelivr of it, and the page needs the internet, unless [you serve the files yourself](docs/reference.md#serving-the-files-yourself).

An API with many routes can also have `openapi.json` [made once](docs/reference.md#keeping-the-document) instead of at each request.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run), beside [thalia](https://github.com/Emerging-Patterns/thalia#install):

<!-- x-release-please-start-version -->
```bend
import thalia-plugin-docs@0.15.0.0/main.bend as Docs
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/thalia-plugin-docs@0.15.0.0>.
<!-- x-release-please-end -->

### With ez

Start a project with [`ez`](https://github.com/Emerging-Patterns/ez), and add thalia, thalia-docs and [ezhttp](https://github.com/Emerging-Patterns/ezhttp), the server in the example:

```bash
git init myapp && cd myapp
ez init myapp
git add -A
ez add Emerging-Patterns/thalia
ez add Emerging-Patterns/thalia --package thalia-docs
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
import 0x.../main.bend as Docs  # your line for thalia-docs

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
    T.serve_with([Docs.scalar("/docs")],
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

A `GET` of `/docs` gets Scalar; `Docs.swagger("/docs")` serves Swagger UI instead. Every other request is answered as before. List it before [thalia-auth](../thalia-auth/), so that the page opens without a token. See [examples/demo/main.bend](examples/demo/main.bend) for a whole server.
