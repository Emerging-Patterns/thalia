# thalia-docs

A plugin for [thalia](https://github.com/Emerging-Patterns/thalia) that serves a page where a person reads an API's endpoints and tries them, from the API's own `/openapi.json`.

The page is one file of about 15 KB. It loads nothing: it works offline, and no other host learns that it was opened.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Under construction.

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/thalia --package thalia-docs
```

## Usage

```bend
import ./thalia-docs/main.bend as Docs

T.serve_with([Docs.page("/docs")], "demo", "1.0", routes(), method, target, headers, body)
```

A `GET` of `/docs` gets the page. Every other request is answered as before. List it before [thalia-auth](../thalia-auth/), so that the page opens without a token. See [examples/demo/main.bend](examples/demo/main.bend) for a whole server.

## Changing the page

The page is [page/page.html](page/page.html). After a change, run `python3 page/generate.py`, which writes `src/page.bend` with the text and the hashes of its policy.
