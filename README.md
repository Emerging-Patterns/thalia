![thalia](https://raw.githubusercontent.com/Emerging-Patterns/.github/main/assets/banners/thalia.png)

# thalia

A web framework for JSON APIs in [Bend 2](https://github.com/bendlang/bend). Write an endpoint as a typed function: thalia parses and validates its inputs, sends what it returns as JSON, and generates the OpenAPI document. It runs on [ezhttp](https://github.com/Emerging-Patterns/ezhttp).

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run):

<!-- x-release-please-start-version -->
```bend
import thalia@0.37.0.0/main.bend as T
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/thalia@0.37.0.0>.
<!-- x-release-please-end -->

### With ez

Start a project with [`ez`](https://github.com/Emerging-Patterns/ez), and add thalia and [ezhttp](https://github.com/Emerging-Patterns/ezhttp), the server in the example:

```bash
git init myapp && cd myapp
ez init myapp
git add -A
ez add Emerging-Patterns/thalia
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

Without ez, run it with `bend main.bend`.

It serves on port 8000, and its OpenAPI document is at `/openapi.json`. See [docs/reference.md](docs/reference.md) for routes, inputs and answers, and [examples/demo/main.bend](examples/demo/main.bend) for more of them.

```
GET /echo/hi?times=2     200  {"text":"hihi","length":4}
GET /echo/hi?times=x     422  {"detail":[{"type":"int_parsing","loc":["query","times"],"msg":"Input should be a valid integer, unable to parse string as an integer","input":"x"}]}
DELETE /echo/hi          405  {"detail":"Method Not Allowed"}
```

## Benchmark

<!-- benchmark -->

Requests per second on one core of GitHub's runner (AMD EPYC 9V45), for the JSON routes of [web-frameworks](https://github.com/the-benchmarker/web-frameworks/blob/master/SCENARIO.md):

| | Dynamic routing | JSON serialization | JSON deserialization |
| :-- | --: | --: | --: |
| Axum (Rust) | 117,387 | 45,654 | 11,431 |
| Gin (Go) | 72,885 | 24,506 | 6,160 |
| Express (Node.js) | 50,197 | 35,142 | 13,871 |
| **thalia (Bend)** | **35,824** | **10,507** | **4,010** |
| FastAPI (Python) | 17,210 | 13,059 | 6,588 |

<!-- /benchmark -->
