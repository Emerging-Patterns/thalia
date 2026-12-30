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

# what needs no token
def open() -> List<&2, String>:
  ["GET /items", "/health"]

T.serve_with([Auth.bearer(open(), is_good), Auth.documented(open())],
  "demo", "1.0", routes(), method, target, headers, body)
```

Every request needs a token but those the list opens. A request without a good one gets a 401 and no route is asked.

- `"GET /items"` opens that method of that path: anyone may read `/items`, while `POST /items` and `DELETE /items` need a token. `GET` opens `HEAD` too, which thalia answers as `GET`.
- `"/health"`, an entry without a method, **opens every method** of the path.
- Methods are compared letter for letter, so `"get /items"` opens nothing that a client sends as `GET`.
- A malformed entry, such as `"GET  /items"` with two blanks or `"GET items"`, opens nothing.

`documented` has `/openapi.json` say which operations need the token (`components.securitySchemes.HTTPBearer`, and `security` on each), so that a generated client sends one and a docs page has a field for it. Give it the same list as `bearer`.

See [examples/demo/main.bend](examples/demo/main.bend) for a whole server.
