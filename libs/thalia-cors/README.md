# thalia-cors

A plugin for [thalia](https://github.com/Emerging-Patterns/thalia) that lets pages of other origins ask an API, by the [Fetch standard's CORS protocol](https://fetch.spec.whatwg.org/#cors-protocol).

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Under construction.

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/thalia --package thalia-cors
```

## Usage

```bend
import ./thalia-cors/main.bend as Cors

T.serve_with([Cors.plugin(Cors.allow(["https://app.example"]))],
  "demo", "1.0", routes(), method, target, headers, body)
```

A browser's preflight is answered by the plugin, and no route is asked. Any other request is answered as before, with the headers of the protocol when its origin is allowed. See [examples/demo/main.bend](examples/demo/main.bend) for a whole server.
