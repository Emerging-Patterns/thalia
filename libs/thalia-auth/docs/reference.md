# thalia-auth reference

| | |
| :-- | :-- |
| `bearer(open, is_good)` | the plugin, for `T.serve_with`: `open` lists [what needs no token](#what-is-open), `is_good` is a `String -> IO(Bool)` that says whether a token is good |
| `documented(open)` | a plugin that has `/openapi.json` say which operations need a token; `open` is that of `bearer`. It asks for none itself |

| A request | Answer |
| :-- | :-- |
| that `open` opens | the route's |
| with a token that is good | the route's |
| with no token, two, or credentials of another scheme | 401, `www-authenticate: Bearer` |
| with a token that isn't good | 401, `www-authenticate: Bearer error="invalid_token"` |

The body of a 401 is `{"detail":"Not authenticated"}`.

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

## The OpenAPI document

With `documented`, the document gets:

- `components.securitySchemes.HTTPBearer`, `{"type":"http","scheme":"bearer"}`;
- on every operation that isn't open, `"security":[{"HTTPBearer":[]}]`, and a 401 among its `responses`: its description is `Not authenticated` and its schema that of a refusal, an object with a text as its `detail`, written in place. A 401 that is there already, from a route's [need](../../../docs/reference.md#routes-that-need-something-first) or [declared refusals](../../../docs/reference.md#refusals-in-the-document), keeps its description, and its schema becomes `anyOf` its own and that one, so that it admits both replies.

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
| With `documented`, the document asks for the token on every operation that isn't open, nothing else in it changes, and no other reply does | [DocumentAsksForTheToken](../laws/DocumentAsksForTheToken.bend) |
| An entry that names a method opens that method of its path only (`GET` also `HEAD`), one that doesn't opens every method, and what no entry names needs a token | [OpenEntryNamesItsMethod](../laws/OpenEntryNamesItsMethod.bend) |
| The token is that of the one `Authorization: Bearer` header there is, after one or more spaces | [TokenIsTheOneShown](../laws/TokenIsTheOneShown.bend) |

- A path is open when the request has it letter for letter as the entry does, up to the `?`: `//items`, `/items/` or `/it%65ms` need a token. There are no patterns: `/files/{name}` can't be opened.
- `/openapi.json` needs a token too, unless the list opens it.
- The OpenAPI document says that a token is needed only with `documented`, which is given the list itself: give both plugins one list.
- With `documented`, each request for `/openapi.json` reads the document and writes it again.
- `is_good` is yours. One that compares a secret with `String.eq` takes longer the more of it is right, which can be measured: compare digests of the two instead.
