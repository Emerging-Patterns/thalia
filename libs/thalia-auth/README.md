# thalia-auth

A plugin for [thalia](https://github.com/Emerging-Patterns/thalia) that asks for a bearer token ([RFC 6750](https://www.rfc-editor.org/rfc/rfc6750)) before any route answers.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Under construction.

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/thalia --package thalia-auth
```

## Usage

```bend
import ./thalia-auth/main.bend as Auth

# whether a token is good, by whatever your program knows
def is_good(token: String) -> IO(Bool):
  ...

T.serve_with([Auth.bearer(["/health"], is_good)],
  "demo", "1.0", routes(), method, target, headers, body)
```

Every path needs a token but the ones listed, here `/health`. A request without a good one gets a 401 and no route is asked. See [examples/demo/main.bend](examples/demo/main.bend) for a whole server.
