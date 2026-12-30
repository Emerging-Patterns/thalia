# thalia-auth reference

| | |
| :-- | :-- |
| `bearer(open, is_good)` | the plugin, for `T.serve_with`: `open` lists the paths that need no token, `is_good` is a `String -> IO(Bool)` that says whether a token is good |
| `documented(open)` | a plugin that has `/openapi.json` say which operations need a token; `open` is that of `bearer`. It asks for none itself |

| A request | Answer |
| :-- | :-- |
| for a path in `open` | the route's |
| with a token that is good | the route's |
| with no token, two, or credentials of another scheme | 401, `www-authenticate: Bearer` |
| with a token that isn't good | 401, `www-authenticate: Bearer error="invalid_token"` |

The body of a 401 is `{"detail":"Not authenticated"}`.

With [thalia-cors](../../thalia-cors/), list that first: a browser sends a preflight without the token.

## The OpenAPI document

With `documented`, the document gets:

- `components.securitySchemes.HTTPBearer`, `{"type":"http","scheme":"bearer"}`;
- on every operation of a path that isn't open, `"security":[{"HTTPBearer":[]}]`, and a 401 among its `responses` unless it has one.

A path is said open when it is listed and written only with characters that a client sends as they are. So a template such as `/users/{id}` needs a token in the document even when `/users/me` is listed: `/users/me` is answered without one, and every other request for the template needs one. Nor is a listed path with a character that has to be written `%..`, such as a space, said open.

The rest of the document stays as it was, in its order. A document that says `security` itself, or has a scheme named `HTTPBearer` already, is left as it is. The two plugins may be listed in either order; a request without a token for `/openapi.json` gets the 401, unless that path is listed.

A handler that has to know who asks takes the header as an input, `T.header(T.field("Authorization", T.text()))`.

## Guarantees and limits

| | Law |
| :-- | :-- |
| Only a request with a good token gets to the routes, or one for an open path | [OnlyGoodTokensGoOn](../laws/OnlyGoodTokensGoOn.bend) |
| With `documented`, the document asks for the token on every operation of a path that isn't open, nothing else in it changes, and no other reply does | [DocumentAsksForTheToken](../laws/DocumentAsksForTheToken.bend) |
| The token is that of the one `Authorization: Bearer` header there is, after one or more spaces | [TokenIsTheOneShown](../laws/TokenIsTheOneShown.bend) |

- A path is open when the request has it letter for letter as it is listed, up to the `?`. There are no patterns: `/files/{name}` can't be opened.
- `/openapi.json` needs a token too, unless it is listed.
- The OpenAPI document says that a token is needed only with `documented`, which is given the open paths itself: give both plugins one list.
- With `documented`, each request for `/openapi.json` reads the document and writes it again.
- `is_good` is yours. One that compares a secret with `String.eq` takes longer the more of it is right, which can be measured: compare digests of the two instead.
