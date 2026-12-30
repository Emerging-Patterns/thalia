![thalia](https://raw.githubusercontent.com/Emerging-Patterns/.github/main/assets/banners/thalia.png)

# thalia

A web framework for JSON APIs in [Bend 2](https://github.com/bendlang/bend). Write an endpoint as a typed function: thalia parses and validates its inputs, sends what it returns as JSON, and generates the OpenAPI document. It runs on [ezhttp](https://github.com/Emerging-Patterns/ezhttp).

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Under construction.

### With ez

Start a project with [`ez`](https://github.com/Emerging-Patterns/ez), and add thalia and [ezhttp](https://github.com/Emerging-Patterns/ezhttp), the server in the example:

```bash
git init myapp && cd myapp
ez init myapp
git add -A
ez add Emerging-Patterns/thalia
ez add ezhttp@0.48.0.0
```

For each package `ez add` prints the line that imports it, `import 0x<hash>/main.bend as Main`. The hash is that of the version you added, so there is no name that stays the same: copy the line, and give it your own name after `as`. `ez lock --upgrade` rewrites these lines when you move to a newer version.

## Usage

Put this in `main.bend`, with the lines `ez add` printed in place of those with `0x...`:

```bend
import Base
import ezhttp@0.48.0.0/main.bend as Http
import ezhttp@0.48.0.0/src/http.bend as Msg
import ezhttp@0.48.0.0/src/server.bend as Server
import 0x.../main.bend as T  # the line ez add printed for thalia

# what is answered
def echoed() -> T.Shape():
  T.named("Echo", T.record([
    T.field("text", T.text()),
    T.needed("length", "in characters", T.whole())]))

# the handler: a function of the route's inputs
def echo(+text: String, +times: U32) -> IO(T.Reply<T.Of(echoed())>):
  +back = String.repeat(text, U32.to_nat(times))
  IO.pure(T.Reply<T.Of(echoed())>, T.Ok{T.make(echoed())(
    "text", back, "length", U32.from_nat(String.length(back)))})

def routes() -> List<&1, T.Route()>:
  [T.get("/echo/{text}", "echo", "The text back.",
    [T.path(T.field("text", T.text())),
      T.query(T.or("times", "how many times", T.between(1, 10), 1))],
    echoed(), echo)]

# one request, from ezhttp's server
def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve("demo", "1.0", routes(), method, target, headers, body),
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

It serves on port 8000, and its OpenAPI document is at `/openapi.json`. See [docs/reference.md](docs/reference.md) for routes, inputs and answers, and [examples/demo/main.bend](examples/demo/main.bend) for more of them.

```
GET /echo/hi?times=2     200  {"text":"hihi","length":4}
GET /echo/hi?times=x     422  {"detail":[{"type":"int_parsing","loc":["query","times"],"msg":"Input should be a valid integer, unable to parse string as an integer","input":"x"}]}
DELETE /echo/hi          405  {"detail":"Method Not Allowed"}
```

## Benchmark

<!-- benchmark -->

Requests per second on one core of GitHub's runner (AMD EPYC 7763), for the JSON routes of [web-frameworks](https://github.com/the-benchmarker/web-frameworks/blob/master/SCENARIO.md):

| | Dynamic routing | JSON serialization | JSON deserialization |
| :-- | --: | --: | --: |
| Axum (Rust) | 86,936 | 31,104 | 7,212 |
| Gin (Go) | 44,001 | 13,359 | 3,405 |
| Express (Node.js) | 16,415 | 11,455 | 5,531 |
| **thalia (Bend)** | **11,145** | **4,599** | **1,123** |
| FastAPI (Python) | 8,761 | 6,605 | 3,442 |

<!-- /benchmark -->
