# thalia-cors reference

| | |
| :-- | :-- |
| `plugin(cfg)` | the plugin, for `T.serve_with` |
| `adorn(cfg)` | the same headers for the replies ezhttp's server writes itself (400, 408, 413, 431) |
| `allow(origins)` | a `cfg`: these origins, `["*"]` for any, with the usual methods, `content-type` and `authorization`, for ten minutes and without cookies |
| `exposing(names, cfg)` | the same, with pages allowed to read these headers of a reply too, such as `["Location", "ETag"]`: a page on another origin reads only a few otherwise |
| `Cfg()` | the type of a `cfg`, ezhttp's `Cfg` of `src/cors.bend` |

For anything else fill in ezhttp's `Cfg` yourself:

```
import ezhttp@0.53.0.0/src/cors.bend as Rules

Rules.Cfg{origins, methods, headers, credentials, max_age, expose}
```

List it first among the plugins, so that a reply another plugin gives has the headers too.

## The server's own replies

A 400, 408, 413 or 431 that ezhttp's server writes reaches no plugin. Start the server with `adorn`, given the plugin's `cfg`:

```
Http.http.serve_forever_octets_adorned(~Unit, ~handle, ~Cors.adorn(cfg()),
  Unit{}, "127.0.0.1", 8000, 0, 60000, 1000000)
```

`cfg` is a def of yours, such as `def cfg() -> Cors.Cfg(): Cors.allow(["https://app.example"])`: the `~` argument is fixed when the program is built, so it can't be a value made while it runs.

For a head that never ended, many 400s and some 431s the server has no headers of the request to give. No origin is known then, and none is named: the reply gets `*` if any origin may ask without cookies, and only `Vary: Origin` otherwise, so a page can't read it.

## Guarantees and limits

| | Law |
| :-- | :-- |
| `exposing` adds names to what a page may read and changes nothing else | [ExposingAddsNames](../laws/ExposingAddsNames.bend) |
| A preflight is answered here and no route is asked; any other request is answered as it would be, with the headers added | [PreflightsStopHere](../laws/PreflightsStopHere.bend) |
| Every reply to a request that is no preflight says `Vary: Origin`, unless all get `*`: also one without an `Origin` or with one that isn't allowed, so that a cache doesn't hand it to another origin | [RepliesVaryByOrigin](../laws/RepliesVaryByOrigin.bend) |
| `adorn` gives a reply of the server's the headers of its request's origin and keeps its status and body; with no `Origin` to go by, no origin is named but the `*` that any request gets | [OwnRepliesCarryTheRules](../laws/OwnRepliesCarryTheRules.bend) |

Which headers those are, and which origins get them, is guaranteed by ezhttp's laws by `Cors`.

- What ezhttp's server answers on its own has the headers only when the server is started with `adorn`, and, unless all get `*`, only when the server has the request's `Origin` to give.
- A preflight that isn't allowed is answered 400, whatever its path. One for a path that no route has is answered as any other.
- A request whose origin isn't allowed is still answered, without the headers of the protocol: it is the browser that keeps the page from reading it.
