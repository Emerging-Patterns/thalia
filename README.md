![thalia](https://raw.githubusercontent.com/Emerging-Patterns/.github/main/assets/banners/thalia.png)

# thalia

Typed JSON APIs over HTTP for [Bend 2](https://github.com/bendlang/bend). Declare a route once to get a typed handler, checked requests, the answer's JSON, and an OpenAPI document at `/openapi.json`, served over [ezhttp](https://github.com/Emerging-Patterns/ezhttp).

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Under construction.

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/thalia
```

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

Answer a request with `T.serve("demo", "1.0", routes(), method, target, headers, body)`; see [examples/demo/main.bend](examples/demo/main.bend) for a whole server.

[Plugins](docs/reference.md#plugins), such as [thalia-cors](libs/thalia-cors/), [thalia-auth](libs/thalia-auth/) and [thalia-log](libs/thalia-log/), go around the routes with `T.serve_with`.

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
