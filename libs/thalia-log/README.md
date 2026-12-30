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

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/thalia --package thalia-log
```

## Usage

```bend
import ./thalia-log/main.bend as Log

T.serve_with([Log.requests()], "demo", "1.0", routes(), method, target, headers, body)
```

List it first, so that a request that another plugin answers is logged too. See [examples/demo/main.bend](examples/demo/main.bend) for a whole server.
