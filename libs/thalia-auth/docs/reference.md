# thalia-auth reference

| | |
| :-- | :-- |
| `bearer(open, is_good)` | the plugin, for `T.serve_with`: `open` lists the paths that need no token, `is_good` is a `String -> IO(Bool)` that says whether a token is good |

| A request | Answer |
| :-- | :-- |
| for a path in `open` | the route's |
| with a token that is good | the route's |
| with no token, two, or credentials of another scheme | 401, `www-authenticate: Bearer` |
| with a token that isn't good | 401, `www-authenticate: Bearer error="invalid_token"` |

The body of a 401 is `{"detail":"Not authenticated"}`.

With [thalia-cors](../../thalia-cors/), list that first: a browser sends a preflight without the token.

A handler that has to know who asks takes the header as an input, `T.header(T.field("Authorization", T.text()))`.

## Guarantees and limits

| | Law |
| :-- | :-- |
| Only a request with a good token gets to the routes, or one for an open path | [OnlyGoodTokensGoOn](../laws/OnlyGoodTokensGoOn.bend) |
| The token is that of the one `Authorization: Bearer` header there is, after one or more spaces | [TokenIsTheOneShown](../laws/TokenIsTheOneShown.bend) |

- A path is open when the request has it letter for letter as it is listed, up to the `?`. There are no patterns: `/files/{name}` can't be opened.
- `/openapi.json` needs a token too, unless it is listed.
- The OpenAPI document doesn't say that a token is needed.
- `is_good` is yours. One that compares a secret with `String.eq` takes longer the more of it is right, which can be measured: compare digests of the two instead.
