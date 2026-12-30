# thalia

Typed JSON APIs over HTTP for [Bend 2](https://github.com/bendlang/bend). Declare a route once to get a typed handler, checked requests, the answer's JSON, and an OpenAPI document at `/openapi.json`, served over [ezhttp](https://github.com/Emerging-Patterns/ezhttp).

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Under construction.

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

<!-- x-release-please-start-version -->
```bash
ez add Emerging-Patterns/thalia v0.2.0 --rename thalia
ez add Emerging-Patterns/thalia v0.2.0 libs/ezschema/main.bend --rename ezschema
```
<!-- x-release-please-end -->

## Usage

```bend
import ./thalia/main.bend as T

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
```

Answer a request with `T.serve("demo", "1.0", routes(), method, target, body)`; see [examples/demo/main.bend](examples/demo/main.bend) for a whole server.

```
GET /echo/hi?times=2     200  {"text":"hihi","length":4}
GET /echo/hi?times=x     422  {"detail":[{"type":"int_parsing","loc":["query","times"],"msg":"Input should be a valid integer, unable to parse string as an integer","input":"x"}]}
DELETE /echo/hi          405  {"detail":"Method Not Allowed"}
```

## Benchmark

<!-- benchmark -->

Requests per second on one core of GitHub's runner (INTEL(R) XEON(R) PLATINUM 8573C), for the JSON routes of [web-frameworks](https://github.com/the-benchmarker/web-frameworks/blob/master/SCENARIO.md):

| | Dynamic routing | JSON serialization | JSON deserialization |
| :-- | --: | --: | --: |
| Axum (Rust) | 123,679 | 32,712 | 8,079 |
| Gin (Go) | 67,166 | 16,270 | 4,013 |
| Express (Node.js) | 33,538 | 22,700 | 8,951 |
| FastAPI (Python) | 11,234 | 8,235 | 4,257 |
| **thalia (Bend)** | **9,499** | **1,821** | **164** |

<!-- /benchmark -->
