# thalia-cors reference

| | |
| :-- | :-- |
| `plugin(cfg)` | the plugin, for `T.serve_with` |
| `allow(origins)` | a `cfg`: these origins, `["*"]` for any, with the usual methods, `content-type` and `authorization`, for ten minutes and without cookies |
| `Cfg()` | the type of a `cfg`, ezhttp's `Cfg` of `src/cors.bend` |

For anything else fill in ezhttp's `Cfg` yourself:

```
import ezhttp@0.47.0.0/src/cors.bend as Rules

Rules.Cfg{origins, methods, headers, credentials, max_age, expose}
```

List it first among the plugins, so that a reply another plugin gives has the headers too.

## Guarantees and limits

| | Law |
| :-- | :-- |
| A preflight is answered here and no route is asked; any other request is answered as it would be, with the headers added | [PreflightsStopHere](../laws/PreflightsStopHere.bend) |

Which headers those are, and which origins get them, is guaranteed by ezhttp's laws by `Cors`.

- A preflight that isn't allowed is answered 400, whatever its path. One for a path that no route has is answered as any other.
- A request whose origin isn't allowed is still answered, without the headers: it is the browser that keeps the page from reading it.
