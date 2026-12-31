# thalia-docs reference

| | |
| :-- | :-- |
| `scalar(path)` | a plugin for `T.serve_with`: Scalar at `path`, such as `"/docs"` |
| `swagger(path)` | a plugin: Swagger UI at `path` |
| `scalar.from(path, folder)` | Scalar, its script loaded from `folder` |
| `swagger.from(path, folder)` | Swagger UI, its script and style loaded from `folder` |

| A request | Answer |
| :-- | :-- |
| `GET` or `HEAD` of `path`, with any query | the page |
| any other method or path | as without the plugin |

`path` is compared letter for letter with what the request has up to the `?`: with `"/docs"`, `/docs/` and `/Docs` are other paths. A route declared at `path` is never asked by `GET`. Both may be listed, at two paths, as in [examples/demo](../examples/demo/main.bend).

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

## With other plugins

| List | Then |
| :-- | :-- |
| `thalia-docs` before [thalia-auth](../../thalia-auth/) | the page opens without a token. It tells nothing of the API: `openapi.json` still needs a token unless the list opens `"GET /openapi.json"`, and neither page asks you for one to load it |
| `thalia-docs` after thalia-auth | the page needs a token, which a browser doesn't send when it opens a page. It gets a 401 unless the list opens `"GET /docs"` |
| [thalia-cors](../../thalia-cors/) first | nothing changes for the page: it asks its own origin only |
| [thalia-log](../../thalia-log/) first | requests for the page are written too |

So open the document (`"GET /openapi.json"` in thalia-auth's list) for the pages to show anything.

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
| A page's reply is made of the folder and the path you gave: nothing of a request gets into it | [ThePageHoldsNothingOfARequest](../laws/ThePageHoldsNothingOfARequest.bend) |
| The way from the page to the API climbs once for each part of the path after the first, and is all of the path that gets into a page: dots and slashes | [ThePageAsksBesideItself](../laws/ThePageAsksBesideItself.bend) |
| `folder` ends neither the attribute of the page nor the source of the policy it is written into | [WhatIsGivenStaysWhereItIsPut](../laws/WhatIsGivenStaysWhereItIsPut.bend) |

No law is about the text of a page, its headers or what Scalar and Swagger UI do: `tests/smoke.sh` asks a server for both pages and checks them against src/pins.bend. It runs no script.

The pages need JavaScript and a current browser.
