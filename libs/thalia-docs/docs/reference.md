# thalia-docs reference

| | |
| :-- | :-- |
| `page(path)` | the plugin, for `T.serve_with`: the page at `path`, such as `"/docs"` |

| A request | Answer |
| :-- | :-- |
| `GET` or `HEAD` of `path`, with any query | the page |
| any other method or path | as without the plugin |

`path` is compared letter for letter with what the request has up to the `?`: with `"/docs"`, `/docs/` and `/Docs` are other paths. A route declared at `path` is never asked by `GET`.

## The page

It asks for `openapi.json` and shows each endpoint: method, path, text, inputs (where they go, type, bounds, default, whether required), the body's and each answer's schema by status. A `$ref` within the document is followed; a schema that holds itself is named the second time. Under "Try it" a form sends the request and shows the status, the headers and the body. An input left empty is not sent. A list takes one value a line, except in a header: a browser sends a header once, so the page sends one value of it and says so when given more. The body is JSON as you type it, started with what is required.

When the document has a bearer scheme, as with [thalia-auth](../../thalia-auth/)'s `documented`, or when `openapi.json` is answered 401, there is a field for the token. The token is sent in `Authorization` to the API, to load the document and with each request. The page keeps it in that field alone: not in storage, a cookie or a URL.

## Behind a proxy

The page finds the API beside itself, by a relative URL: at `"/docs"` it asks for `openapi.json`, at `"/help/docs"` for `../openapi.json`. So a proxy may serve the whole API under a prefix.

## With other plugins

| List | Then |
| :-- | :-- |
| `thalia-docs` before [thalia-auth](../../thalia-auth/) | the page opens without a token. It tells nothing of the API: `openapi.json` still needs a token unless the list opens `"GET /openapi.json"`, and the page asks you for one |
| `thalia-docs` after thalia-auth | the page needs a token, which a browser doesn't send when it opens a page. It gets a 401 unless the list opens `"GET /docs"` |
| [thalia-cors](../../thalia-cors/) first | nothing changes for the page: it asks its own origin only |
| [thalia-log](../../thalia-log/) first | requests for the page are written too |

## What the page is sent with

- `Content-Security-Policy`: `default-src 'none'`, the page's own style and script by their SHA-256, `connect-src 'self'`, `img-src data:` (for an empty icon), `base-uri 'none'`, `form-action 'none'`, `frame-ancestors 'none'`.
- `X-Content-Type-Options: nosniff`, `X-Frame-Options: DENY`, `Referrer-Policy: no-referrer`.

Everything from the document and from replies is put into the page as text, never as HTML.

## Guarantees and limits

| | Law |
| :-- | :-- |
| Only a `GET` or a `HEAD` of the path is answered by the plugin; anything else goes on as it was | [OtherRequestsGoOn](../laws/OtherRequestsGoOn.bend) |
| The page's reply is the same whatever the request holds: nothing of a request gets into the page | [ThePageHoldsNothingOfARequest](../laws/ThePageHoldsNothingOfARequest.bend) |
| The way from the page to the API climbs once for each part of the path after the first | [ThePageAsksBesideItself](../laws/ThePageAsksBesideItself.bend) |

No law is about the text of the page, its script or its headers: `tests/smoke.sh` asks a server for the headers and checks the hashes against the page as it arrives, and `tests/page.sh` checks that `src/page.bend` is what `page/page.html` gives. Neither runs the script.

- The page needs JavaScript.
- A `$ref` to another file or host is shown by its name and not followed.
- A schema is shown 6 levels deep and 400 fields at most.
- A browser sends no `Cookie`, `Host` and some other headers that a form sets, sends no `TRACE`, no body with a `GET`, and no `.` or `..` as a part of a path.
- A reply's body is shown as text; JSON over 200,000 characters is not set on lines.
