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
import ezhttp@0.61.0.0/src/cors.bend as Rules

Rules.Cfg{origins, methods, headers, credentials, max_age, expose}
```

| Field | Type | |
| :-- | :-- | :-- |
| `origins` | `List<&2, String>` | such as `https://app.example`, compared exactly; `*` for any, without cookies |
| `methods` | `List<&2, String>` | what a preflight allows |
| `headers` | `List<&2, String>` | the headers a page may send |
| `credentials` | `Bool` | whether a page's script may read the reply to a request with the user's cookies, and whether such a request that needs a preflight is sent at all. One that needs none, such as a form's `POST`, brings the cookies and runs whatever this says: `False{}` is no protection against other sites |
| `max_age` | `String` | seconds a browser may keep a preflight's answer, as text: `"600"` |
| `expose` | `List<&2, String>` | the headers of a reply a page may read |

For a front end on another origin that logs in with a cookie:

```
def cfg() -> Cors.Cfg():
  Cors.exposing(["Location"], Rules.Cfg{["https://app.example"],
    ["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE"], ["content-type"],
    True{}, "600", []})
```

The page asks with `fetch(url, {credentials: "include"})`.

With `*` among the origins, `credentials` counts as `False{}`, for the origins
named beside it too: every origin is answered `*` and no reply allows cookies, so
a browser keeps a page that sent them from reading it, while public requests go
on as before. For a login in a cookie, name the origins and leave `*` out.
ezhttp's own `Rules.cors` functions, used without this plugin, don't do this:
they answer such a `cfg` by naming whatever origin asked.

List it before every plugin that may answer by itself, such as [thalia-auth](../../thalia-auth/), so that such a reply has the headers too. [thalia-log](../../thalia-log/) gives no reply of its own and goes before it, so that preflights are logged.

The `Access-Control-*` headers that answer a request are the plugin's alone: `-Allow-Origin`, `-Allow-Credentials`, `-Expose-Headers`, `-Allow-Methods`, `-Allow-Headers` and `-Max-Age`, in any letters. One that a handler, or a plugin listed after this one, puts on a reply is taken off, for every origin: a browser refuses a reply with two `Access-Control-Allow-Origin`, and a handler's `*` would open what `cfg` refuses. What may be asked is said in `cfg`.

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
| With `*` among the origins no reply allows cookies or names an origin; a `cfg` without it is answered as it is given | [StarSendsNoCookies](../laws/StarSendsNoCookies.bend) |
| A preflight is answered here and no route is asked; any other request is answered as it would be, with the headers added | [PreflightsStopHere](../laws/PreflightsStopHere.bend) |
| Every reply to a request that is no preflight says `Vary: Origin`, unless all get `*`: also one without an `Origin` or with one that isn't allowed, so that a cache doesn't hand it to another origin | [RepliesVaryByOrigin](../laws/RepliesVaryByOrigin.bend) |
| A reply has each header of the protocol once, the plugin's, whatever a handler or another plugin put there; its other headers are kept | [OneOfEachHeader](../laws/OneOfEachHeader.bend) |
| `adorn` gives a reply of the server's the headers of its request's origin and keeps its status and body; with no `Origin` to go by, no origin is named but the `*` that any request gets | [OwnRepliesCarryTheRules](../laws/OwnRepliesCarryTheRules.bend) |

Which headers those are, and which origins get them, is guaranteed by ezhttp's laws by `Cors`.

- What ezhttp's server answers on its own has the headers only when the server is started with `adorn`, and, unless all get `*`, only when the server has the request's `Origin` to give.
- A preflight that isn't allowed is answered 400, whatever its path. One for a path that no route has is answered as any other.
- A request whose origin isn't allowed is still answered, without the headers of the protocol: it is the browser that keeps the page from reading it.
