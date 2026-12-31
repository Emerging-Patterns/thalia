# thalia-auth reference

| | |
| :-- | :-- |
| `bearer(open, is_good)` | the plugin, for `T.serve_with`: `open` lists [what needs no token](#what-is-open), `is_good` is a `String -> IO(Bool)` that says whether a token is good |
| `documented(open)` | a plugin that has `/openapi.json` say which operations need a token; `open` is that of `bearer`. It asks for none itself |
| `bearer_for(asked, open, pages, is_good)` | the plugin that opens [routes by their ids](#open-by-route): `asked` is `T.asked(routes())`, `open` the ids, `pages` what is read without a token and is no route |
| `documented_for(asked, open)` | `documented` for `bearer_for`; give it the same `asked` and `open` |
| `bearer_with(body, open, is_good)`, `documented_with(body, open)` | those two with [a 401 body of your own](#a-401-body-of-your-own) |
| `bearer_for_with(body, asked, open, pages, is_good)`, `documented_for_with(body, asked, open)` | the same, by route |

Use `bearer_for` when the app has routes with path inputs to open, or an open and a closed part: it opens what a route answers, however the request writes its path. Use `bearer` for a few fixed paths, or to open what no id names, such as every method of a path.

| A request | Answer |
| :-- | :-- |
| that `open` opens | the route's |
| with a token that is good | the route's |
| with no token, two, or credentials of another scheme | 401, `www-authenticate: Bearer` |
| with a token that isn't good | 401, `www-authenticate: Bearer error="invalid_token"` |

The body of a 401 is `{"detail":"Not authenticated"}`, unless you give [your own](#a-401-body-of-your-own).

## A 401 body of your own

An app whose [errors have a shape of its own](../../../docs/reference.md#errors-of-your-own-shape) (`T.serve_errors`) doesn't reach the plugin's 401 that way: give the plugins the body, as JSON from ezjson 1.15.0.0 (`ez add ezjson@1.15.0.0`).

```bend
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value

def denied() -> Value.Json:
  Json.obj([("code", Json.num("401")),
    ("message", Json.str("Not authenticated"))])

T.serve_errors(errors(), [Auth.bearer_with(denied(), open(), is_good),
    Auth.documented_with(denied(), open())],
  "demo", "1.0", routes(), method, target, headers, body)
```

The body is sent for a missing token and for a bad one. The status and `www-authenticate` stay as above. `/openapi.json` reads the schema off the body: an object with these members, each of its JSON type (`string`, `number`, `boolean`, `object`, `array` or `null`), all required. It says nothing of what is inside an object or an array. Give both plugins the same value. The library can't check that the body is of your `T.errors` shape: write it so.

## What is open

| Entry | Opens |
| :-- | :-- |
| `"GET /items"` | `GET /items`, and `HEAD /items`, which thalia answers as `GET` |
| `"POST /items"`, or another method | that method of the path, and no other |
| `"/items"` | **every method** of the path: `POST` and `DELETE` too |

- A method is what stands before the first blank, the path what stands after it. The path starts with `/`, or is `*`, as in `"OPTIONS *"`.
- Methods are compared letter for letter, as HTTP's are case-sensitive. `"get /items"` opens only a request whose method is `get`.
- A malformed entry opens nothing that a client would send: two blanks, a blank before the method, a tab in place of the blank, `"GET items"` or `"GET/items"`. Nothing warns of it: the requests it was meant for get a 401.

With [thalia-cors](../../thalia-cors/), list that first: a browser sends a preflight without the token.

## Open by route

```bend
def open() -> List<&2, String>:
  ["list_items", "show_item"]

T.serve_with([Auth.bearer_for(T.asked(routes()), open(), ["/openapi.json"],
      is_good), Auth.documented_for(T.asked(routes()), open())],
  "demo", "1.0", routes(), method, target, headers, body)
```

`open` lists the `id` of each route that needs no token, the second part of `T.get("/items/{id}", "show_item", ..)`. thalia's `T.asked` says which route a request is for by the lookup that answers it, so there is nothing to match twice: `/items/{id}` is open for every value of `id`, `/items/%65xport` is the route that `/items/export` is, and a route that is added later is closed until it is listed.

| A request | Without a good token |
| :-- | :-- |
| for a listed route, and `HEAD` for a listed `GET` one | the route's answer |
| for any other route | 401 |
| `OPTIONS`, a 404 or a 405 | 401, as with `bearer`: a stranger isn't told which paths there are |
| `GET` or `HEAD` of a path in `pages` that no route answers | what is there |

- Give `T.asked` the list of routes that is served. Another list, or the same in another order, says other routes than those that answer.
- A route listed before another takes its requests: with `GET /items/export` before `GET /items/{id}`, `export` stays closed while `show_item` is open. In the other order `/items/export` is a request for `show_item`, and is open with it.
- `pages` are paths, letter for letter, for what is no route: `/openapi.json`, and [thalia-docs](../../thalia-docs/)' page. An entry never opens a route.
- An id that no route has, a typo for one, opens nothing, and nothing says so: the route you meant stays a 401.
- An id that two routes have opens neither. Give each route its own.
- A route in a [group](../../../docs/reference.md#groups-and-files) is listed by its own id, as any other: a group has none, and can't be opened as a whole.
- A plugin that answers in place of a route has no id. When a listed route's path takes its path too, as `/{page}` takes `/docs`, it is open with that route.
- List only one of `bearer` and `bearer_for`: each refuses on its own, so two of them open only what both open.

With `documented_for`, the `security` and the 401 are on every operation whose request is for a route that isn't listed, templates included: `get /items/{id}` asks for no token when `show_item` is listed.

## The OpenAPI document

With `documented`, the document gets:

- `components.securitySchemes.HTTPBearer`, `{"type":"http","scheme":"bearer"}`;
- on every operation that isn't open, `"security":[{"HTTPBearer":[]}]`, and a 401 among its `responses`: its description is `Not authenticated` and its schema that of a refusal, an object with a text as its `detail` (with `documented_with`, that of [your body](#a-401-body-of-your-own)), written in place. A 401 that is there already, from a route's [need](../../../docs/reference.md#routes-that-need-something-first) or [declared refusals](../../../docs/reference.md#refusals-in-the-document), keeps its description, and its schema becomes `anyOf` its own and that one, so that it admits both replies.

The document and `bearer` judge an entry by one rule, operation by operation: with `"GET /items"`, the `get` of `/items` asks for no token and its `post` does.

An operation is said open only when its path is written with characters that a client sends as they are. So a template such as `/users/{id}` needs a token in the document even when `"GET /users/me"` is listed: `/users/me` is answered without one, and every other request for the template needs one. Nor is a listed path with a character that has to be written `%..`, such as a space, said open.

The rest of the document stays as it was, in its order. A document that says `security` itself, or has a scheme named `HTTPBearer` already, is left as it is. The two plugins may be listed in either order; a request without a token for `/openapi.json` gets the 401, unless the list opens it.

A handler that has to know who asks takes the header as an input, `T.header(T.field("Authorization", T.text()))`.

## Users from another service

A service such as [Authelia](https://www.authelia.com/integration/trusted-header-sso/introduction/) can keep the users. The proxy asks it about each request and passes on who asks in the headers `Remote-User`, `Remote-Groups`, `Remote-Name` and `Remote-Email`. No plugin is needed: thalia's [`T.route_for`](../../../docs/reference.md#routes-that-need-something-first) reads them.

**Any app that trusts such headers has to be reachable only through the proxy** (listen on `127.0.0.1` or a private network), **and the proxy has to remove a client's own.** In the Caddyfile below the `request_header -Remote-...` lines do that; Caddy 2.10.0 to 2.11.1 [did not do it by itself](https://github.com/caddyserver/caddy/security/advisories/GHSA-7r4p-vjf4-gxv4).

```bend
type User is Data:
  User{name: String, groups: List<&2, String>}

def user(name: String, groups: Maybe<&2, String>) -> User:
  User{name, String.split(Maybe.default(&2, String, groups, ""), ',')}

def signed_in() -> T.Needs<User>:
  T.Needs{[T.header(T.field("Remote-User", T.text.between(1, 200))),
      T.header(T.optional("Remote-Groups", "", T.text()))],
    (401, "Not signed in."), [],
    name => groups => IO.pure(T.Reply<User>, T.Ok{user(name, groups)})}

T.route_for(User, signed_in(), "GET", "/me", "me", "Who you are.", [], 200,
  T.text(), who => me(who))
```

- A request without `Remote-User`, with an empty one, or with either header twice is a 401 and no handler runs. `T.text.between` is what refuses the empty name.
- `Remote-Groups` is the group names with commas between them. Compare a whole name, `List.contains(~String, ~String.eq, groups, "admins")`, not a part of the text: `not-admins` has `admins` in it. A group whose name has a comma reads as two.
- `Remote-Name` and `Remote-Email` are read the same way. A proxy that uses other header names: write those.

A whole app with a route for one group is [examples/forwarded](../examples/forwarded/main.bend). [tests/forwarded.sh](../tests/forwarded.sh) runs it behind Caddy and Authelia with these two files ([tests/forwarded](../tests/forwarded)), on one machine, with names under `.localhost` and certificates that Caddy makes. For real use, take your own domain, certificates and users, and see Authelia's documentation for its other settings.

`Caddyfile`:

```
{
	admin off
	# Caddy makes its own certificates and leaves the system's store alone
	skip_install_trust
	http_port 18080
	https_port 18443
}

auth.example.localhost {
	bind 127.0.0.1
	tls internal
	reverse_proxy 127.0.0.1:19091
}

notes.example.localhost {
	bind 127.0.0.1
	tls internal
	route {
		# the client's own are removed before anything else
		request_header -Remote-User
		request_header -Remote-Groups
		request_header -Remote-Name
		request_header -Remote-Email
		forward_auth 127.0.0.1:19091 {
			uri /api/authz/forward-auth
			copy_headers Remote-User Remote-Groups Remote-Name Remote-Email
		}
		reverse_proxy 127.0.0.1:18000
	}
}
```

Authelia's `authelia.yml`, with `AUTHELIA_SESSION_SECRET`, `AUTHELIA_STORAGE_ENCRYPTION_KEY` and `AUTHELIA_IDENTITY_VALIDATION_RESET_PASSWORD_JWT_SECRET` in the environment:

```yaml
# Authelia for a try on one machine: users in a file, one factor. The three
# secrets are given in the environment.
server:
  address: 'tcp://127.0.0.1:19091/'
log:
  level: 'warn'
authentication_backend:
  file:
    path: 'users.yml'
access_control:
  default_policy: 'deny'
  rules:
    - domain: 'notes.example.localhost'
      policy: 'one_factor'
session:
  cookies:
    - domain: 'example.localhost'
      authelia_url: 'https://auth.example.localhost:18443'
storage:
  local:
    path: 'db.sqlite3'
notifier:
  filesystem:
    filename: 'notification.txt'
ntp:
  disable_startup_check: true
```

## Guarantees and limits

| | Law |
| :-- | :-- |
| Only a request with a good token gets to the routes, or one that is open | [OnlyGoodTokensGoOn](../laws/OnlyGoodTokensGoOn.bend) |
| With `bearer_for`, a request for a route whose id isn't listed never gets to it without a good token, and a page opens no route | [OnlyListedRoutesAreOpen](../laws/OnlyListedRoutesAreOpen.bend), with thalia's [AskedRouteIsTheOneThatAnswers](../../../laws/AskedRouteIsTheOneThatAnswers.bend) |
| With `documented_for`, the document asks for the token on every operation whose route isn't listed, by the rule that the plugin goes by | [DocumentAsksByRoute](../laws/DocumentAsksByRoute.bend) |
| With `documented`, the document asks for the token on every operation that isn't open, nothing else in it changes, and no other reply does | [DocumentAsksForTheToken](../laws/DocumentAsksForTheToken.bend) |
| An entry that names a method opens that method of its path only (`GET` also `HEAD`), one that doesn't opens every method, and what no entry names needs a token | [OpenEntryNamesItsMethod](../laws/OpenEntryNamesItsMethod.bend) |
| A body of your own changes the 401's body only, a refused request never gets to the routes, and the document takes the 401's schema from that body | [RefusalBodyIsTheApps](../laws/RefusalBodyIsTheApps.bend) |
| The token is that of the one `Authorization: Bearer` header there is, after one or more spaces | [TokenIsTheOneShown](../laws/TokenIsTheOneShown.bend) |

- A path is open when the request has it letter for letter as the entry does, up to the `?`: `//items`, `/items/` or `/it%65ms` need a token. There are no patterns: `/files/{name}` can't be opened with `bearer`; [open it by its route](#open-by-route).
- `/openapi.json` needs a token too, unless the list opens it.
- The OpenAPI document says that a token is needed only with `documented`, which is given the list itself: give both plugins one list.
- With `documented`, each request for `/openapi.json` reads the document and writes it again.
- `is_good` is yours. One that compares a secret with `String.eq` takes longer the more of it is right, which can be measured: compare digests of the two instead.
