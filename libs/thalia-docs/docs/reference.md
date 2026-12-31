# thalia-docs reference

| | |
| :-- | :-- |
| `scalar(path)` | a plugin for `T.serve_with`: Scalar at `path`, such as `"/docs"` |
| `swagger(path)` | a plugin: Swagger UI at `path` |
| `scalar.from(path, folder)` | Scalar, its script loaded from `folder` |
| `swagger.from(path, folder)` | Swagger UI, its script and style loaded from `folder` |
| `prepared(serve)` | the reply with the document, made before serving: see [Keeping the document](#keeping-the-document) |
| `prepared.errors(serve)` | the same for `T.serve_errors` |
| `document(made)` | a plugin: `/openapi.json` answered with that reply |

| A request | Answer |
| :-- | :-- |
| `GET` or `HEAD` of `path`, with any query | the page |
| any other method or path | as without the plugin |

`path` is compared letter for letter with what the request has up to the `?`: with `"/docs"`, `/docs/` and `/Docs` are other paths. A route declared at `path` is never asked by `GET`. Both may be listed, at two paths, as in [examples/demo](../examples/demo/main.bend).

## Keeping the document

thalia builds `openapi.json` at every request for it, which costs more the more routes there are, and the pages ask for it each time they are opened. `prepared` has it made once and `document` answers it from then on. CPU for one `GET`, with thalia-log, thalia-cors, thalia-auth and both pages listed, native build:

| Routes | 10 | 50 | 300 |
| :-- | --: | --: | --: |
| Built at each request | 2.4 ms | 8.0 ms | 45 ms |
| Kept | 0.7 ms | 1.2 ms | 3.6 ms |

A small API has no need of it. It takes the document's time once before the port is open (17 ms at 300 routes) and its memory for as long as the program runs (8 MB at 300).

It is made in `main` and handed to each request by the server, as [a database is](../../../docs/reference.md#a-database-for-the-handlers). `prepared` takes your `T.serve_with` without its last four arguments:

```bend
# one request
def handle(made: Msg.Reply, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve_with([Docs.scalar("/docs"), Auth.bearer(open(), is_good),
        Docs.document(made), Auth.documented(open())],
      "demo", "1.0", routes(), method, target, headers, body),
    Server.server.text)

# make the document, then serve
@unsafe def main() -> IO(Unit):
  IO.bind(Msg.Reply, Unit,
    Docs.prepared(T.serve_with([Auth.documented(open())], "demo", "1.0",
      routes())),
    made => Http.http.serve_forever_octets(~Msg.Reply, ~handle, made,
      "127.0.0.1", 8000, 0, 60000))
```

A server hands `handle` one value, so an app with [a database](../../../docs/reference.md#a-database-for-the-handlers) puts the two in a type of its own. It is `Data`, and `handle` matches it before the request: the other order doesn't compile.

```bend
# what the server hands to each request
type Kept is Data:
  Kept{db: Db.Db, made: Msg.Reply}

# one request
def handle(state: Kept, req: Server.Raw) -> IO(Server.Answer):
  Kept{base, made} = state
  Server.Raw{method, target, headers, body} = req
  +db = base
  IO.bind(Msg.Reply, Server.Answer,
    T.serve_with([Docs.scalar("/docs"), Docs.document(made)],
      "notes", "1.0.0", routes(db), method, target, headers, body),
    Server.server.text)

# makes the document of the open database's routes, serves, and closes the file
@unsafe def serve(+db: Db.Db) -> IO(Unit):
  do IO<Unit>:
    made : Msg.Reply <- Docs.prepared(T.serve_with([], "notes", "1.0.0",
      routes(db)))
    Http.http.serve_forever_octets(~Kept, ~handle, Kept{db, made},
      "127.0.0.1", 8000, 0, 60000)
    got : Db.Reply(Unit) <- Db.close(db)
    closed(got)
```

`routes` and `closed` are those of [ezsqlite's examples/api](../../ezsqlite/examples/api/main.bend).

With errors of your own, give `prepared.errors` your `T.serve_errors` in the same way, without the request: `Docs.prepared.errors(T.serve_errors(errors(), [...], "demo", "1.0", routes()))`. There are two because Bend tells the two serve calls apart by their types. `prepared.errors` takes `T.serve` too.

Which plugin goes in which list:

| Plugin | In the request's list | In `prepared`'s |
| :-- | :-- | :-- |
| one that asks who may see, such as `Auth.bearer` | **before `document`** | no |
| one that changes the document, such as `Auth.documented` | after `document` | yes |
| one that works on each request, such as thalia-log and thalia-cors | before `document` | no |

- `document` answers whoever gets to it. **Listed before `Auth.bearer`, it gives a closed document to a client without a token.**
- Only a 200 is kept. When `prepared` got something else, such as the 401 of an `Auth.bearer` in its list, every request goes on to the routes, and the document is built each time as without the plugin. That is why `Auth.documented` stays in the request's list too.
- The document is the one made at start: it must not depend on the request.

## What is loaded, and from where

| Page | Files | From |
| :-- | :-- | :-- |
| Scalar 1.89.0 (MIT) | `standalone.js`, about 4.9 MB | `cdn.jsdelivr.net/npm/@scalar/api-reference@1.89.0/dist/browser/` |
| Swagger UI 5.36.0 (Apache-2.0) | `swagger-ui-bundle.js`, about 1.8 MB, and `swagger-ui.css` | `cdn.jsdelivr.net/npm/swagger-ui-dist@5.36.0/` |

Nothing of either is in this package. Sizes are before compression.

- jsDelivr learns the reader's address, their browser, and the origin of your API (`Origin` is sent, which the hash check needs). It is not told the path. A browser keeps the files for up to a year, so not every visit asks.
- Each file is held to its SHA-384: a changed file is not run, and the page stays blank.
- Both pages ask your API for `openapi.json` beside themselves and send your requests there. With a current Chrome, neither asked any other host while a document was loaded and requests were sent. That is what was seen, not a proof: the policy below is what stops a script's request elsewhere.
- Scalar is told to send no telemetry and to leave out its AI chat, MCP, developer tools (share, deploy, make an SDK), "open in client" and AI links. It is given no request proxy, so "Send" goes from the browser to your API.
- Swagger UI is told to ask no validator.
- Scalar's page links to scalar.com ("Powered by Scalar"). A link is followed only if you click it.
- A token typed into either page was not found in cookies or browser storage afterwards.

## Serving the files yourself

For an app that must work offline, or that may not use a CDN, give the folder the files are in:

```bend
Docs.scalar.from("/docs", "/static/")
Docs.swagger.from("/docs", "https://files.example.com/swagger-ui/5.36.0/")
```

`folder` ends in `/`. It is a full address (`http://` or `https://`) or a path on your API's own origin; `//host/...` doesn't work. thalia-docs serves no files: your app or your proxy does. They must be the files of the versions above, or the hash refuses them. They are in the npm packages `@scalar/api-reference` (under `dist/browser/`) and `swagger-ui-dist`. Files on another host need `Access-Control-Allow-Origin`.

## Moving a version on

The versions and hashes are in [src/pins.bend](../src/pins.bend).

1. Change the version in the folder's address.
2. Take the new hash of each file, and write it after `sha384-`:
   ```bash
   curl -sL https://cdn.jsdelivr.net/npm/swagger-ui-dist@5.36.0/swagger-ui.css \
     | openssl dgst -sha384 -binary | openssl base64 -A
   ```
3. Run `tests/smoke.sh`, then open both pages of examples/demo in a browser with its console and network tab open: no errors, no other host, a request and one with a token answered. The smoke test loads nothing, so only this finds a wrong hash, or a new thing the page asks for.
4. Change the versions in this file.

The two start-up scripts in main.bend have their SHA-256 beside them; the smoke test fails if a script changes and its hash doesn't.

## Behind a proxy

The page finds the document by a relative URL, and sends requests beside it: at `"/docs"` it asks for `openapi.json`, at `"/help/docs"` for `../openapi.json`. So a proxy may serve the whole API under a prefix. A `folder` that starts with `/` is from the origin's root, not under the prefix.

Scalar sends requests there whatever `servers` the document has. Swagger UI does so only when the document names none, as thalia's doesn't.

## Cookie inputs

A route with a [cookie input](../../../docs/reference.md#cookies) can't be tried with a value typed into either page: a browser lets no script set the `Cookie` header. What is sent is the cookie the browser already has for your API's origin, so log in there first, or ask with another client. Swagger UI shows the typed value in its `curl` line, which does send it.

## With other plugins

| List | Then |
| :-- | :-- |
| `scalar` or `swagger` before [thalia-auth](../../thalia-auth/) | the page opens without a token. It tells nothing of the API: `openapi.json` still needs a token unless the list opens `"GET /openapi.json"`, and neither page asks you for one to load it |
| `scalar` or `swagger` after thalia-auth | the page needs a token, which a browser doesn't send when it opens a page. It gets a 401 unless the list opens `"GET /docs"` |
| [thalia-cors](../../thalia-cors/) first | nothing changes for the page: it asks its own origin only |
| [thalia-log](../../thalia-log/) first | requests for the page are written too |

So open the document (`"GET /openapi.json"` in thalia-auth's list) for the pages to show anything. `document` is the other way round: [after thalia-auth](#keeping-the-document).

## What a page is sent with

`Content-Security-Policy`, where each script is named by its address or its SHA-256:

| | Scalar | Swagger UI |
| :-- | :-- | :-- |
| `default-src` | `'none'` | `'none'` |
| `script-src` | its file, and the page's start-up script | its file, and the page's start-up script |
| `style-src` | `'unsafe-inline'` | its file |
| `img-src` | `data:` | `data:` |
| `connect-src` | `'self'` | `'self'` |
| `base-uri`, `form-action`, `frame-ancestors` | `'none'` | `'none'` |

Scalar writes its style into the page as it runs, so it needs `'unsafe-inline'` for styles; neither needs `'unsafe-eval'` or `'unsafe-inline'` scripts. An image from another host in a description of yours is not shown.

And `X-Content-Type-Options: nosniff`, `X-Frame-Options: DENY`, `Referrer-Policy: no-referrer`.

## Guarantees and limits

| | Law |
| :-- | :-- |
| Only a `GET` or a `HEAD` of the path is answered by the plugin; anything else goes on as it was | [OtherRequestsGoOn](../laws/OtherRequestsGoOn.bend) |
| `document` answers only a `GET` or a `HEAD` of `/openapi.json`, with what `prepared` got when that is a 200, and when the app would answer the same, the answer is the app's | [TheDocumentIsKept](../laws/TheDocumentIsKept.bend) |
| A page's reply is made of the folder and the path you gave: nothing of a request gets into it | [ThePageHoldsNothingOfARequest](../laws/ThePageHoldsNothingOfARequest.bend) |
| The way from the page to the API climbs once for each part of the path after the first, and is all of the path that gets into a page: dots and slashes | [ThePageAsksBesideItself](../laws/ThePageAsksBesideItself.bend) |
| `folder` ends neither the attribute of the page nor the source of the policy it is written into | [WhatIsGivenStaysWhereItIsPut](../laws/WhatIsGivenStaysWhereItIsPut.bend) |

No law is about the text of a page, its headers or what Scalar and Swagger UI do: `tests/smoke.sh` asks a server for both pages and checks them against src/pins.bend. It runs no script.

The pages need JavaScript and a current browser.
