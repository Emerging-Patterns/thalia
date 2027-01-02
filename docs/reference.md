# thalia reference

## Shapes and fields

| Shape | A handler gets |
| :-- | :-- |
| `text()`, `one_of(names)` | `String` |
| `text.between(1, 200)` | `String` of 1 to 200 characters |
| `date_time()` | `String`: an RFC 3339 date-time, as it was sent |
| `whole()`, `between(1, 50)` | `U32`, 0 to 4294967295 |
| `integer()`, `integer.between(T.minus(10), T.plus(10))` | `T.Int()`, as far below 0 as above |
| `decimal()` | `T.Decimal()`: its digits as they were sent, `12.40` too |
| `flag()` | `Bool` |
| `list(shape)` | `List<&2, T.Of(shape)>` |
| `nullable(shape)` | `Maybe<&2, T.Of(shape)>` |
| `record(fields)`, `named(name, shape)` | `T.Of(shape)`, made with `T.make` |
| `record.strict(fields)` | as `record(fields)`, and no other member |
| `map(shape)` | `List` of `(name, value)`, of any names |
| `object()`, `any()` | ezjson's `Json` |

`text.between(least, most)` counts characters (code points), as JSON Schema's `minLength` and `maxLength` do, so `é` is one and an emoji is one, while a letter with a combining accent is two. A text that is too short is told as `string_too_short` with `ctx` `{"min_length": 1}`, one that is too long as `string_too_long` with `max_length`. Nothing is trimmed. Bounds the wrong way round compile, as those of `between` do, and no text fits them.

`date_time()` takes RFC 3339's `date-time`, `2026-12-30T18:00:00Z` or `2026-12-30t19:30:00.25+01:30`, and gives the text as it was sent. The offset has to be there, `T` and `Z` may be lower-case, a space in place of the `T` is not taken, and the date has to exist: no `02-30`, and `02-29` only in a leap year. A leap second (`:60`) is refused. What is not one is told as `datetime_parsing`.

A field is `field(name, shape)`, or `needed(name, says, shape)` with a text for
the document, `optional(name, says, shape)`, a `Maybe`, or
`or(name, says, shape, value)` with the value that stands in for a missing one,
or `omittable(name, says, shape)`, a `Maybe` that no `null` is read as.

A missing `optional` is `None`. A `null` in one is `None` too, unless its shape is `nullable`: then it is `Some{None}`. So `optional("due", "", nullable(text()))` gives `None` for `{}`, `Some{None}` for `{"due":null}` and `Some{Some{..}}` for a text, and a PATCH can clear a field or leave it alone. An answer writes them back the same way: `None` is left out, `Some{None}` written as `null`. A query or a header has no `null`: there such a field is `None` or `Some{Some{..}}`.

An `omittable` field is `None` when left out, but a `null` in it is read by its shape, so it is a 422 unless the shape takes one (`nullable`, `any`). The document has it as not required, with no `null`. For a PATCH where `null` must not mean "leave it alone":

```
T.body(T.omittable("title", "", T.text.between(1, 200)))
{}                  200, the handler gets None
{"title":null}      422, string_type at ["body", "title"]
```

A `record` that is nested in another lets members it has no field for pass. A `record.strict` refuses them as `extra_forbidden`, at the way to each, wherever it stands, and the document says `additionalProperties: false`.

```
T.field("article", T.record.strict([T.field("title", T.text())]))
{"article":{"title":"Dune"}}            read
{"article":{"title":"Dune","titel":1}}  extra_forbidden at ["article", "titel"]
```

A `map` is an object whose names aren't known beforehand and whose values are all of one shape. The handler gets them in the object's order, and what it answers is written as an object in the order of its list. The document says `additionalProperties` with the values' schema. A name that comes twice is refused as `duplicate_forbidden`, and an answer with a name twice is not sent: it is 500. It is for bodies and answers, as `object()` is.

```
T.field("errors", T.map(T.list(T.text())))
{"errors":{"email":["is taken"]}}   the handler gets [("email", ["is taken"])]
{"errors":{"email":"is taken"}}     list_type at ["errors", "email"]
```

A handler writes the type of such an input as it does a record's, `T.Of(..)` of the shape:

```
def tagged(+tags: T.Of(T.map(T.text()))) -> IO(T.Reply<T.Of(T.map(T.text()))>):
  IO.pure(T.Reply<T.Of(T.map(T.text()))>, T.Ok{tags})
```

The client chooses a map's names, how many and how long, and a map costs more than a list: a request with one member took 17% more instructions than the same one into a record, and a 1 MB map of 100,000 names took 0.7 s to read, where a list of those names took 0.1 s.

A record's value is made with `T.make`: each field after its name, in the order
they are declared, as in `T.make(echoed())("text", "hi", "length", 2)`.
It is a tuple of its fields' values in that order, with `Unit{}` at the end. A field is read by taking the tuple apart.
For a record of a `title` and its `pages`:

```
(title, (pages, _)) = book
```

[ezsqlite](../libs/ezsqlite/) also reads one by its name:
`Db.at(shape, "pages", book)`.

Errors have the form pydantic's have: under `detail` a list, each with its `type`, `loc`, `msg` and `input`.

## Routes

`T.serve` and `T.serve_with` take a list of routes. Each is declared by one call:

| Call | Method | Status of an answer |
| :-- | :-- | :-- |
| `T.get(path, id, says, inputs, answer, handler)` | GET | 200 |
| `T.post(path, id, says, inputs, answer, handler)` | POST | 200 |
| `T.put(path, id, says, inputs, answer, handler)` | PUT | 200 |
| `T.patch(path, id, says, inputs, answer, handler)` | PATCH | 200 |
| `T.delete(path, id, says, inputs, handler)` | DELETE | 204 |
| `T.route(method, path, id, says, inputs, status, answer, handler)` | the one given | the one given |

One list literal holds about 240 of them. Past that the build fails with `an arity over 247`, so more routes go in several lists, joined with `List.append`.

| Argument | |
| :-- | :-- |
| `method` | the method, in capitals |
| `path` | starts with `/`; `{name}` is the path input `name` |
| `id` | the route's name for programs: its `operationId` in the document |
| `says` | the route's `description` in the document |
| `inputs` | [what it takes](#inputs), in the handler's order |
| `status` | the status of an answer, such as 201 |
| `answer` | the [shape](#shapes-and-fields) of an answer |
| `handler` | a function of the inputs that gives `IO(T.Reply<T.Of(answer)>)` |

The handler takes one argument for each input, of the input's type, and each is
written with a `+`, such as `+name: String`. Without it the route doesn't
compile. A route with no inputs takes the answer itself, such as `health()`.
It answers `T.Ok{value}`, or refuses with `T.No{status, why}` or with [problems of its own](#errors-of-your-own-shape), each [with headers](#headers-on-an-answer) if it has some.

Every request makes `routes()` anew, and Bend works an argument out when the
call is made. So what `health()` computes before its first step of IO is computed
for every request, whichever route it asks for: a heavy one slows the whole API.
Put such work after a step:

```
def health() -> IO(T.Reply<U32>):
  do IO<T.Reply<U32>>:
    now : Unit <- IO.pure(Unit, Unit{})
    count()  # worked out only when /health is asked
```

A handler with inputs is a function, and its work waits until it is called.
Other arguments of a route, such as the default of `T.or`, are worked out for
every request and can't be put off, so keep them cheap.

`T.delete` takes no shape, as a 204 has no body: its handler gives
`IO(T.Reply<Unit>)` and answers `T.Ok{Unit{}}`. For a DELETE that answers
something, use `T.route`:

```
T.route("POST", "/notes", "add", "A new note.", [T.body(T.field("text", T.text()))],
  201, note(), add)
T.delete("/notes/{id}", "drop", "Takes a note away.",
  [T.path(T.field("id", T.whole()))], drop)
```

## Groups and files

A list of routes is a value, so a large API keeps one in each file and joins
them with `List.concat`. `T.tagged(name, routes)` puts routes in a group: the
document gives each of their operations the `tags` `[name]`, and Scalar and
Swagger UI show them under that heading.

```
# notes.bend
def routes() -> List<&1, T.Route()>:
  T.tagged("Notes",
    [T.get("/notes", "list", "Every note.", [], T.list(T.text()), notes()),
      T.post("/notes", "add", "A new note.", [T.body(T.field("text", T.text()))],
        T.text(), add)])

# main.bend
import ./notes.bend as Notes
import ./users.bend as Users

def routes() -> List<&1, T.Route()>:
  List.concat(&1, T.Route(), [Notes.routes(), Users.routes()])
```

The groups are headed in the order of their first operation in the document,
which follows that of the routes. Of one group inside another the inner name
stands, so `T.tagged("Other", all)` names the routes of `all` that have no
group, and `""` names none. `T.refuses` and `T.sends` go on a route, not on a
group. A group costs a request nothing for each of its routes.

## Statuses

The status of a `route` is 200 to 599. A handler refuses with `T.No{status, why}`; one outside that range is sent as 500, since a client would not take it for the answer. A 204, a 205 and a 304 have no body in HTTP: they are sent with none and no `content-type`, whatever the handler answers, and the document gives a route of one no content. A route with inputs whose own status is 422 has one answer under 422 in the document, `anyOf` its own and the errors'.

## Errors of your own shape

A client that expects its errors in a form of its own gets them so. `T.errors(shape, told)` is a shape and a function that makes a value of it, and `T.serve_errors` answers as `T.serve_with` does, with every error in that shape:

```
def problem() -> T.Shape():
  T.named("Problem", T.record([T.field("status", T.whole()),
    T.field("message", T.text())]))

def first(problems: List<&2, T.Problem>) -> String:
  match problems:
    case Nil{}:
      "Wrong request"
    case Con{T.Problem{_, _, msg}, _}:
      msg

def message(why: T.Why) -> String:
  match why:
    case T.Reason{text}:
      text
    case T.Problems{problems}:
      first(problems)

def problem_of(+status: U32, +why: T.Why) -> T.Of(problem()):
  T.make(problem())("status", status, "message", message(why))

def errors() -> T.Errors():
  T.errors(problem(), problem_of)

T.serve_errors(errors(), [], "demo", "1.0", routes(), method, target, headers, body)
```

The function gets the status that is sent and why, both written with a `+` as a handler's arguments are:

| `why` | From |
| :-- | :-- |
| `T.Reason{text}` | a handler's `T.No`, a 404, a 405, a 415 |
| `T.Problems{list}` | a 422, a handler's `T.Wrong`, an answer that isn't of its shape |

A `T.Problem{kind, loc, msg}` is one entry of the usual `detail` list: `kind` its `type`, such as `missing`, `loc` the way to the place, such as `["body", "email"]` (a place in a list is its number, as a text), and `msg` what is said of it. A program tells errors apart by `kind`, which is the stable part; `msg` is for people and may be worded anew. The [kinds](../libs/ezschema/docs/reference.md#kinds-of-errors) are ezschema's; thalia adds `json_type`, for an answer that holds what is no JSON value.

A handler that refuses for more than one thing, or for one field, answers `T.Wrong{status, [T.Problem{"value_error", ["body", "email"], "is taken"}]}`, with `value_error` or a kind of its own. It has the status and headers of a `T.No`, and without a shape of your own it is sent as `{"detail": [..]}`, each entry with its kind as `type`. A program that matches every case of `T.Reply` needs one for it.

Only the body changes: status and headers are as they were. In `/openapi.json` the two errors' shapes, `HTTPValidationError` and `HTTPRefusal`, are then yours; the shape can't use those names or `ValidationError`. When an error can't be put into your shape, the reply is the one you would get without it: a value that isn't of the shape after all, such as a text longer than `T.text.between` allows, a status that is none, or a header that can't be sent. Those are the replies the document doesn't describe. What a plugin answers itself is its own.

The few requests ezhttp's server answers before thalia sees them (400, 408, 413 and 431) keep their form; ezhttp's `adorn`, given to the server, can shape them.

## Inputs

| | Where a request has it |
| :-- | :-- |
| `path(field)` | `{name}` in the route's path |
| `query(field)` | a name in the query |
| `header(field)` | a header, its name in small letters or capitals |
| `cookie(field)` | a [cookie](#cookies), its name letter for letter |
| `body(field)` | a member of the JSON object in the body |

A name that comes twice in the query or the headers gives its last value, or all of them when the field is a `list`. A cookie that comes twice gives its first.

### Cookies

`T.cookie(field)` reads one cookie of the request's `Cookie` headers. It is an
input as a header is: it may be optional or have a default, it is checked by its
shape, the error says `["cookie", name]`, and the document says `in: cookie`. A
name no cookie can have, one that is no token of RFC 9110 (empty, or with a
blank, `;` or `=` in it), doesn't compile.

The headers' pairs are one list. Each is cut at `;`, then at its first `=`, and
the blanks around the name and the value go. A piece with no `=` is no cookie.
The value is otherwise as it was sent: nothing is percent-decoded, and quotes
stay, since a browser keeps them as part of the value. Starlette, and so
FastAPI, takes them off.

When a name comes twice, a field that is not a list gets the first value, as
most servers give it (Starlette gives the last), and a `list` gets all of them.
A browser sends the cookie with the longer path first, so no order keeps out a
cookie that another host of your domain set: it can give its cookie a longer
path than yours. A name that starts with `__Host-` does keep it out, as a
browser takes such a cookie only from the host itself, with `Secure` and
`Path=/`.

A login in a cookie, set, read and cleared (`Ok` of `Unit` with status 204 is
[an answer with no body](#routes)):

```
def login(+name: String, +password: String) -> IO(T.Reply<Unit>):
  IO.pure(T.Reply<Unit>, T.with_headers(Unit,
    [("Set-Cookie", "__Host-session=" ++ session_for(name, password) ++
      "; Path=/; Secure; HttpOnly; SameSite=Lax")],
    T.Ok{Unit{}}))

def me(+session: String) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{owner_of(session)})

def logout(+_session: String) -> IO(T.Reply<Unit>):
  IO.pure(T.Reply<Unit>, T.with_headers(Unit,
    [("Set-Cookie",
      "__Host-session=; Max-Age=0; Path=/; Secure; HttpOnly; SameSite=Lax")],
    T.Ok{Unit{}}))

def session() -> T.Input():
  T.cookie(T.field("__Host-session", T.text()))

def routes() -> List<&1, T.Route()>:
  [T.route("POST", "/login", "login", "",
      [T.body(T.field("name", T.text())),
        T.body(T.field("password", T.text()))], 204, T.record([]), login),
    T.get("/me", "me", "", [session()], T.text(), me),
    T.route("POST", "/logout", "logout", "", [session()], 204, T.record([]),
      logout)]
```

A request without the cookie is answered 422, as any missing input is, and the
handler doesn't run. To answer 401 or send the reader to a login page, make the
cookie `optional` and refuse in the handler.

`session_for` and `owner_of` are yours: thalia makes no session and checks
none. Clearing a cookie takes the same name, `Path` and `Domain` as setting it.

A request to a route with a body input, whose body isn't empty, must say that
it is JSON, with a `Content-Type` of `application/json` or
`application/<anything>+json`, in any letters, with or without parameters:

```
curl -H 'Content-Type: application/json' -d '{"a":7,"b":2}' http://localhost:8000/divide
```

With none, with another type, or with several `Content-Type` fields that don't
name one type, the answer is 415, `{"detail":"Send the body with Content-Type:
application/json"}`: none of the body is read and the handler doesn't run. A
browser lets a page of any site send `text/plain`, a form's type or no type to
another address without asking first, so otherwise such a page could change
things in an API on the reader's own machine or network that asks for no login.
For a JSON type it asks first, which [thalia-cors](../libs/thalia-cors/)
answers for the origins it is given. `curl -d` alone says a form's type. An
empty body needs no type, and a route with no body input doesn't look. The
document has the 415 on each route with a body, and a route that
[declares](#refusals-in-the-document) a 415 of its own is told of with its own
words, once.

That keeps other sites' pages off the routes that have a body input, and off
no other. A route without one, such as a `POST` that only has a name in its
path, runs for a form that any site sends, with the user's cookies. An API
whose login is a cookie keeps such a cookie from other sites with `SameSite=Lax`
or `Strict`, or, where it needs `SameSite=None`, has each route that changes
something check the `origin` header.

A body must be UTF-8, and a `\u` escape in it may not be half of a surrogate pair without its other half: a route with a body input refuses either with 422, as `json_invalid`, wherever in the body it stands. A text of thalia can't hold half a pair, so taking such a body would hand the handler something the client didn't send. U+FFFD that was sent, well formed, is taken like any character. In the path, the query and the headers, octets that are not UTF-8, sent raw or as `%` escapes, are not refused: they are read as U+FFFD.

A JSON body may not have the name of a body input twice, and no record inside it the name of one of its fields: the second is refused with 422, as `duplicate_forbidden`, with the way to the name and its value. Names are compared as they are read, so `"a"` and `"\u0061"` are one. Without this thalia would take one value while a proxy in front of it may take the other. A name that nothing reads is treated as other such names are, however often it comes, and what a handler takes as raw JSON, `object()` or `any()`, is handed on as it came.

What `object()` and `any()` take is ezjson's `Json`, whose type also has the cells that arrays and objects are made of (`JNil`, `JCons`, `JPair`, `JBind`), and numbers of any text. No request brings one in, but a handler can make one. An answer that holds one isn't sent: it is 500, `json_type`. As a default it doesn't compile, and neither does a default of such a shape that isn't a literal: use an `optional` field and put the value in its place in the handler.

```
POST /divide {"a":7,"a":9,"b":1}
422 {"detail":[{"type":"duplicate_forbidden","loc":["body","a"],"msg":"Duplicate inputs are not permitted","input":9}]}
```

OpenAPI has tools ignore a header input named `Accept`, `Content-Type` or `Authorization`; the route is still given it.

## Refusals in the document

A handler may refuse with any status, and the document doesn't know which. A
route says which in front of its declaration, each as a status and what is said
of it:

```
T.refuses([(404, "No such note."), (409, "The note is closed.")],
  T.patch("/notes/{id}", "change", "Changes a note.",
    [T.path(T.field("id", T.whole())), T.body(T.field("text", T.text()))],
    note(), change))
```

The document then has those statuses among the route's `responses`, each with
its description and the schema of a refusal, `{"detail": string}`, which is
under `components` as `HTTPRefusal`:

```
"404": {"description": "No such note.", "content": {"application/json":
  {"schema": {"$ref": "#/components/schemas/HTTPRefusal"}}}}
```

Declaring is telling: the server answers as before, and a handler can still
refuse with a status that isn't declared. A list that several routes share is a
`def` of the type `List<&2, T.Refusal()>`. `T.refuses` around `T.refuses` adds
to it.

A status is 400 to 599, is not that of the route's own answer, and is declared
once. 422 can be declared only on a route without inputs: with inputs the
document already has it, with the errors' shape, and a handler's own 422 is not
told of. Each status has to be one the compiler can work out. A description may
be any text.

## Routes that need something first

`T.route_for` is a route whose handler also gets a value worked out from the request before it, such as who asks. A `T.Needs<A>` says how:

```
def signed_in() -> T.Needs<User>:
  T.Needs{[T.header(T.field("X-Api-Key", T.text()))],
    (401, "Not signed in."), [(403, "Not allowed.")],
    key => user_of(key)}            # IO(T.Reply<User>)

T.route_for(User, signed_in(), "GET", "/me", "me", "Who you are.", [], 200,
  T.text(), user => me(user))
```

It is not tied to users: the same serves a tenant, an API key or a locale. A
`find` that asks a database takes it from the function that makes the `Needs`:
`def signed_in(+db: Db.Db)`, with `key => user_of(db, key)` as `find`.

The four parts of a `Needs` are its inputs (query, header and cookie ones), the refusal when one of them is missing or doesn't fit or one of its headers comes twice, the other refusals `find` gives, and `find`, which gets the inputs as a handler does and answers `T.Ok{value}` or a refusal. The need is read and refused before the route's own inputs are looked at, so a request without a user and with a bad body is a 401, not a 422. Headers that `find` puts on a refusal are sent; those it puts on a value are not. The route's handler takes the value first, so a handler that takes a `User` doesn't compile on `T.get` or `T.route`.

With [`T.serve_errors`](#errors-in-your-own-shape) the need's refusals are in your shape, as a handler's are.

The document has the need's inputs and refusals on each such route. A route whose only inputs are its need's is told of with a 422 that it never gives.

## Headers on an answer

`T.with_headers(A, headers, reply)` puts headers on a reply, a refusal too.
`A` is the reply's type, as for `T.then`:

```
T.with_headers(T.Of(note()), [("Location", "/notes/7")], T.Ok{made})
```

```
T.with_headers(T.Of(note()), [
    ("Set-Cookie", "session=abc; Path=/; Secure; HttpOnly; SameSite=Lax"),
    ("Set-Cookie", "theme=dark; Path=/; Secure; SameSite=Lax")],
  T.Ok{made})
```

thalia makes no cookies: `Secure` keeps one off plain HTTP, `HttpOnly` from the
page's scripts, `SameSite` from other sites' requests.

A handler reads the cookies a request brings by [`T.cookie`](#cookies). A page's
script can't set the `cookie` header, and never sees an `HttpOnly` cookie: the
browser sends it.

The headers are sent after `content-type`, in their order, and a name that comes
twice is sent twice. `T.then` keeps those of an earlier step, before those of a
later one, also when the later one refuses. A 204 and a 304 have them too.

Some are not to be sent, and make the answer a 500,
`{"detail":"A header of the answer can't be sent"}`, with none of the handler's
headers:

- a name that is no token (RFC 9110 §5.6.2): empty, or with a space, a colon or
  a character beyond ASCII;
- `Content-Type`, `Content-Length`, `Transfer-Encoding`, `Connection`,
  `Keep-Alive`, `Upgrade`, `TE` and `Trailer`, in any letters: thalia or the
  server writes them, and a second `Content-Length` would be another account of
  where the answer ends;
- a value with a control character other than a tab, a CR or LF among them.

It is a 500 because the handler asked for something that can't be done, which
dropping or rewriting would hide. Most values are made while the program runs, so
this is checked then. Characters beyond ASCII are sent in a value as UTF-8. RFC
9110 §5.5 allows such octets but asks for ASCII, and many clients read them as
Latin-1: percent-encode what a client has to read back, such as a path in a
`Location`.

A page on another origin reads only a few headers unless thalia-cors is told to
expose more.

The document tells of the headers a route declares, each under its status, as a
text:

```
T.sends([(201, "Location", "Where the note is.")], T.route("POST", "/notes", ..))
```

It goes before or after `T.refuses`; a status with no other answer gets one. It
is not checked that a handler sets what is declared, or only that. A status
outside 200 to 599, a name that may not be set, or one declared twice under a
status doesn't compile.

## What doesn't compile

A record is filled by its fields' names. Two that are swapped, one left out or
one typed wrong are errors:

```
T.make(echoed())("length", 2, "text", "hi")
- expected : a function type
- observed : TheNextFieldIs<"text", "length">
```

So is a route that is served:

- whose path and inputs don't agree
- at `/openapi.json`, where the document is
- with a brace that is not around a whole `{name}`, or with an empty name
- with a path input that has a `?`, `#`, `:`, `!` or `[` in its name, which the document can't have
- with a shape named `ValidationError`, `HTTPValidationError` or `HTTPRefusal`, as the document's own shapes are
- with a shape whose name is empty or has more than letters, digits, `.`, `-` and `_`
- with a status outside 200 to 599, or one the compiler can't work out
- with [refusals](#refusals-in-the-document) or [headers](#headers-on-an-answer) declared wrong
- whose handler is of other types than its own

The compiler says which in the route's type, `T.serve` and the lists of routes
taking only a `T.Route()`:

```
T.get("/echo/{words}", "echo", "", [T.path(T.field("text", T.text()))], echoed(), echo)
- expected : src/route.Route<src/route.Sound{}>
- observed : src/route.Route<src/route.RouteDeclaredWrong{"a {name} in the path has no path input"}>
```

```
T.refuses([(200, "Fine.")], T.get("/notes", "list", "", [], T.list(note()), list))
- expected : src/route.Route<src/route.Sound{}>
- observed : src/route.Route<src/route.RefusalsDeclaredWrong{"a refusal's status is not 400 to 599"}>
```

A route declared wrong that no program takes as a `T.Route()` type-checks, but
can't be served. The compiler alone looks: a server does none of this while it
runs.

## A handler of several steps

`then` hands a step's value to the next one, or stops at a refusal; `reading`
does so with a last step that needs no IO.

```
T.then(A, B, first, a => second(a))
```

## A request and its reply

`T.serve(title, version, routes, method, target, headers, body)` answers one request, as `IO(Msg.Reply)`. `title` and `version` are those of the document at `/openapi.json`. `T.serve_with` takes [plugins](#plugins) before them, and `T.serve_errors` [the errors' shape](#errors-of-your-own-shape) and then plugins.

| Argument | |
| :-- | :-- |
| `method` | `"GET"`, `"POST"`, in capitals |
| `target` | the path and the query, `"/echo/hi?times=2"` |
| `headers` | `List<&2, Msg.Header>`, each an `Msg.H{name, value}` |
| `body` | `Bytes.Bytes`: the octets that arrived |

A route's path is matched against the whole of the target's path, and there is no prefix to mount routes under. For one such as `/api`, write it in each route's path, which the document then shows as it is asked. Or take it off the target before `T.serve`, which answers `/api/openapi.json` too but leaves the prefix out of the document's paths, so a client made from the document has to be told it.

The reply is `Msg.Reply{status, headers, body}`, its body a `String`, or `Msg.Torn{why}`. `Server.server.text` makes ezhttp's answer of it, and writes the body as UTF-8.

To make a request's body of a text, use `Wire.wire.octets(text)`, which gives its UTF-8. `Bytes.from_string(text)` keeps the low 8 bits of each character, so it is right for ASCII only: a body with `é` or an emoji made with it is not UTF-8, and is refused with 422 `json_invalid`.

An app meets these names:

| Import | What it has |
| :-- | :-- |
| `import ezhttp@0.62.0.0/main.bend as Http` | `Http.http.serve_forever_octets`, the server |
| `import ezhttp@0.62.0.0/src/http.bend as Msg` | `Header` and `H`, `Request`, `Reply` |
| `import ezhttp@0.62.0.0/src/log.bend as Log` | `log.err`, a line to stderr |
| `import ezhttp@0.62.0.0/src/server.bend as Server` | `Raw`, the request a server's handler gets, `Answer`, `server.text` |
| `import ezhttp@0.62.0.0/src/wirespec.bend as Wire` | `wire.octets` |
| `import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes` | `Bytes`, to name the type of a body |
| `import ezjson@1.15.0.0/main.bend as Json` | `Json.obj` and the rest, to make a value of `object()` or `any()` |
| `import ezjson@1.15.0.0/src/value.bend as Value` | `Value.Json`, the type of such a value |

## Testing

An app is tested without a server or a network: a test calls its handlers, or `T.serve` as ezhttp's server would, and looks at what comes back. `bend test.bend` runs it, with no build. `IO.die` ends it with a failing exit code.

Keep the test in a file of its own that imports the app's: the app's `main` is not run. This is [examples/demo/test.bend](../examples/demo/test.bend):

<!--- skip doccmd[all]: next -->

```bend
import Base
import ezhttp@0.62.0.0/src/http.bend as Msg
import ezhttp@0.62.0.0/src/wirespec.bend as Wire
import ../../main.bend as T
import ./main.bend as App

# one request to the app, its body labelled as JSON
def ask(method: String, target: String, body: String) -> IO(Msg.Reply):
  T.serve("demo", "1.0.0", App.routes(), method, target,
    [Msg.H{"content-type", "application/json"}], Wire.wire.octets(body))

# a reply as one text: its status and its body
def line(reply: Msg.Reply) -> String:
  match reply:
    case Msg.Torn{why}:
      why
    case Msg.Reply{status, _, body}:
      U32.show(status) ++ " " ++ body

# ends the test unless the two are the same
def same(ok: Bool, want: String, got: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.die(Unit, 1, "wanted " ++ want ++ "\n   got " ++ got)

# one text is what is wanted of it
def must(+want: String, +got: String) -> IO(Unit):
  same(String.eq(want, got), want, got)

# asks, and holds the answer against the one wanted
def expect(want: String, act: IO(Msg.Reply)) -> IO(Unit):
  IO.bind(Msg.Reply, Unit, act, reply => must(want, line(reply)))

# what a handler answered, when it is a Bool
def answer(reply: T.Reply<Bool>) -> String:
  match reply:
    case T.Ok{True{}}:
      "true"
    case T.Ok{False{}}:
      "false"
    case _:
      "refused"

# the requests
def main() -> IO(Unit):
  do IO<Unit>:
    # a handler is a function: it can be called with its inputs
    less : T.Reply<Bool> <- App.less(T.minus(3), T.plus(2))
    must("true", answer(less))
    # the whole app: routes, inputs, checks and the JSON of the answer
    expect("200 {\"text\":\"hihi\",\"length\":4}",
      ask("GET", "/echo/hi?times=2", ""))
    expect("200 {\"times\":3,\"rest\":1}",
      ask("POST", "/divide", "{\"a\":7,\"b\":2}"))
    expect("400 {\"detail\":\"b is 0\"}",
      ask("POST", "/divide", "{\"a\":7,\"b\":0}"))
    expect("200 \"grüß bend\"",
      ask("PUT", "/greeting/bend", "{\"word\":\"grüß\"}"))
    expect("404 {\"detail\":\"Not Found\"}", ask("GET", "/nothing", ""))
    IO.print("ok")
```

thalia has no test functions of its own: `ask`, `line` and `expect` above are the whole of it, and are yours to change, say to send a token.

A handler gives a `T.Reply<A>`: `T.Ok{value}`, `T.No{status, why}`, `T.Wrong{status, problems}`, or `T.Headed{headers, reply}` around one of them. `answer` above reads a bare `Ok` only. A reply of `T.serve` has its headers in `Msg.Reply{status, headers, body}`.

What ezhttp's server does itself is not there: its limits, the requests it answers with 400, 408, 413 or 431, and leaving the body out of a HEAD. Ask a running server for those, as [tests/smoke.sh](../tests/smoke.sh) does.

### With a database

Open one in memory with the app's own upgrades, and give it to `routes`. Each run then starts empty:

<!--- group doccmd[all]: start -->

<!--- invisible-code-block: bend
import Base
import ../../libs/ezsqlite/main.bend as Db
import ../../libs/ezsqlite/examples/api/main.bend as Api
-->

```bend
def opened() -> IO(Db.Reply(Db.Db)):
  Db.open(":memory:", 1000, Api.upgrades(), [Api.add(), Api.every(), Api.one()])
```

<!--- group doccmd[all]: end -->

[ezsqlite's examples/api/test.bend](../libs/ezsqlite/examples/api/test.bend) is such a test: it adds a note, reads it back and asks for one that isn't there. It needs SQLite as the app does: the system's `libsqlite3`, or the one `BEND_LIBSQLITE` names.

## A database for the handlers

A handler is a function of its inputs only, so what else it needs is given to
it where the route is declared. `routes(db)` takes the open database, and a
route names its handler as `list(db)`: `def list(+db: Db.Db)` is a handler of no
inputs.

The server hands it to each request: `Http.http.serve_forever_octets` takes its
type and a value of it, and calls `handle` with that value.

```
def handle(state: Db.Db, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  +db = state
  ...

Http.http.serve_forever_octets(~Db.Db, ~handle, db, "127.0.0.1", 8000, 0, 60000)
```

A step, `Db.read` or `Db.write`, hands its function a `Db.Conn`, the connection
to query with. A function that runs queries takes it as an argument,
`+conn: Db.Conn`, and it is used only inside that step.

A step says no with `Db.stop(A, status, at, msg)`: the status a client is to
get, where in what it sent the fault is (`[]` for no place) and what it is
told. The step stops there and nothing it wrote is kept. `Db.answer` makes the
handler's reply of a step, so an app writes this once:

<!--- group doccmd[all]: start -->

<!--- invisible-code-block: bend
import Base
import ezhttp@0.62.0.0/src/log.bend as Log
import thalia@X.Y.Z.0/main.bend as T
import ../../libs/ezsqlite/main.bend as Db

def note() -> Db.Shape():
  Db.named("Note", Db.record([
    Db.field("id", Db.whole()),
    Db.field("text", Db.text())]))

def one() -> Db.Query():
  Db.select([Db.field("id", Db.whole())], note(),
    "SELECT * FROM notes WHERE id = :id")
-->

```bend
# what a step answered, as a handler's answer
def answer(-A: Data, step: IO(Db.Reply(A))) -> IO(T.Reply<A>):
  Db.answer(A, T.Reply<A>, step, Log.log.err, value => T.Ok{value},
    status => _at => msg => T.No{status, msg})

# the row of an id, when there is one
def there(got: Maybe<&2, T.Of(note())>) -> IO(Db.Reply(T.Of(note()))):
  match got:
    case None{}:
      Db.stop(T.Of(note()), 404, [], "no such note")
    case Some{row}:
      IO.pure(Db.Reply(T.Of(note())), Done{row})

def show(+db: Db.Db, +id: U32) -> IO(T.Reply<T.Of(note())>):
  answer(T.Of(note()),
    Db.read(T.Of(note()), db, conn =>
      Db.then(Maybe<&2, T.Of(note())>, T.Of(note()),
        Db.first(one(), conn)("id", id), got => there(got))))
```

<!--- group doccmd[all]: end -->

`Log` is ezhttp's `src/log.bend`. When the database can't do a step, its `why`
goes to the log and the client gets a status and "the database refused". To
name the field that is at fault, answer with a problem instead:
`status => at => msg => T.Wrong{status, [T.Problem{"value_error", at, msg}]}`.

For a title that is taken, or an id that names nothing, ezsqlite's [`on_unique` and `on_foreign`](../libs/ezsqlite/docs/reference.md#a-constraint-that-is-the-clients-fault) make that `stop` of the constraint that broke.

Here `note()` is a row's shape and `one()` the query for one id, as in
[ezsqlite's examples/api](../libs/ezsqlite/examples/api/main.bend). `show(db)`
is then the handler of a route with one path input. Note the
brackets: ezsqlite's is `Db.Reply(A)`, thalia's `T.Reply<A>`.

`handle` takes the state without a `+`. A copy is made inside, after the request
is taken apart. [ezsqlite's examples/api](../libs/ezsqlite/examples/api/main.bend)
is a whole program of this kind. A server that keeps nothing gives `~Unit` and
`Unit{}`.

## Stopping

On Linux, `Http.http.serve_forever_octets` returns after `SIGTERM` or `SIGINT`: it takes no new connections, answers the requests it has begun, ends the connections that wait for one, and comes back. What the program does next is the place to close what it opened:

```
do IO<Unit>:
  Http.http.serve_forever_octets(~Db.Db, ~handle, db, "127.0.0.1", 8000, 0, 60000)
  got : Db.Reply(Unit) <- Db.close(db)
  closed(got)
```

`db` is used twice, so it is bound as `+db`. A plugin's work for a request, such as thalia-log's line, is done before the reply is sent, and so is a handler's write to the database: what was answered is there.

A request can still be lost. One not answered within 8 seconds is cut off, with no reply or part of one, and its write may or may not have happened. One sent just as a waiting connection is ended is never read. And under load, a connection that is being set up as the listener closes can be reset: ezhttp saw it in 10 of 270 stops under 50 busy clients, never more than one request in a stop, and more often the more new connections a second there are.

The 8 seconds are set by `Http.http.stop.within(ms)` before serving (`0` turns the clean stop off). The serve has returned half a second after them, and 1 second after them the process is ended, with status 0, if it still runs: what comes after the serve has to be quick. A second signal, such as a second Ctrl-C, ends the process at once, with status 128 plus the signal's number: nothing after the serve runs, such as `db.close`. A write whose request was answered is in the database all the same. On macOS and in JS builds a signal ends the process at once, and nothing after the serve runs. ezhttp's [reference](https://github.com/Emerging-Patterns/ezhttp/blob/main/docs/reference.md#stopping) has the rest.

## A JavaScript build

`bend` builds by the name it is given: with `.js` it writes JavaScript in place of a native binary, and [Bun](https://bun.sh) runs it with the same arguments.

```bash
bend main.bend -o myapp.js
bun myapp.js
```

An app with ezsqlite finds SQLite there as the native one does, [by `BEND_LIBSQLITE`](../libs/ezsqlite/) if the system's is too old. Two things differ: [a signal ends the process at once](#stopping), and [every query runs on the server's one thread](#one-thread).

## One thread

The server runs on one thread. A handler that computes for long holds up every
other request until it is done. A slow query of
[ezsqlite](../libs/ezsqlite/docs/reference.md#while-a-query-runs) doesn't, in a
native binary: it runs beside the server's thread, and holds up only the steps
that wait for its connection.

## Plugins

What isn't primary to an API of routes goes around it as a plugin. `serve_with` is `serve` with a list of them:

```
T.serve_with([first, second], "demo", "1.0", routes(), method, target, headers, body)
```

A plugin is a function of the request and of what answers it, in ezhttp's types, so a package that has one needs nothing of thalia's:

```
Msg.Request -> (Unit -> IO(Msg.Reply)) -> IO(Msg.Reply)
```

It answers in place of the routes, or asks for their reply, once, and hands it on as it is or changed. The first in the list sees the request first and the reply last. The body of the request it gets is empty: only the route that answers reads that.

They are those of `Msg`, ezhttp's `src/http.bend`:

| Type | Its cases |
| :-- | :-- |
| `Msg.Request` | `Request{method, target, headers, body}`, and `Bad{why}` for one that couldn't be read, which thalia gives no plugin |
| `Msg.Reply` | `Reply{status, headers, body}`, and `Torn{why}` for none |
| `Msg.Header` | `H{name, value}`, the name as it was sent, in any letters |

**A plugin gets the target as it was sent, while a route is matched after percent-decoding.** A route at `/admin/stats` also answers `/%61dmin/stats`, so a plugin that asks `String.starts_with(target, "/admin/")` lets that request past. To compare as the routes do, cut the path off at the `?` with ezhttp's `Qs.target.path`, split it at each `/`, and only then decode each part with `Qs.unquote`: a `%2F` is part of a part, not a `/` between two. This asks a bearer token of every path under `/admin`, and of no other:

<!--- group doccmd[all]: start -->

<!--- invisible-code-block: bend
import Base
import ezhttp@0.62.0.0/src/http.bend as Msg
import ../../libs/thalia-auth/main.bend as Auth

def is_good(token: String) -> IO(Bool):
  IO.pure(Bool, String.eq(token, "s3cret"))
-->

```bend
import ezhttp@0.62.0.0/src/qs.bend as Qs

# whether a path's first part, decoded, is "admin"
def admin.first(parts: List<&2, String>) -> Bool:
  match parts:
    case _root <> first <> _more:
      String.eq(Qs.unquote(first), "admin")
    case _:
      False{}

# whether a request is for a route under /admin
def admin.asked(asked: Msg.Request) -> Bool:
  match asked:
    case Msg.Bad{_}:
      False{}
    case Msg.Request{_, target, _, _}:
      admin.first(String.split(Qs.target.path(target), '/'))

# thalia-auth's plugin for those, and no plugin for the rest
def admin.guard(
  admin: Bool,
  asked: Msg.Request,
  next: Unit -> IO(Msg.Reply)
) -> IO(Msg.Reply):
  match admin:
    case True{}:
      Auth.bearer([], is_good)(asked, next)
    case False{}:
      next(Unit{})

# the plugin
def guard(asked: Msg.Request, next: Unit -> IO(Msg.Reply)) -> IO(Msg.Reply):
  +kept = asked
  admin.guard(admin.asked(kept), kept, next)
```

<!--- group doccmd[all]: end -->

`Auth` is [thalia-auth](../libs/thalia-auth/) and `is_good` is yours. `Auth.documented` is told what is open, not what is guarded, so it can't describe such a plugin. A `HEAD` is answered as a `GET`, so a plugin that looks at the method takes both.

The plugins that come with thalia compare the target letter for letter: thalia-auth's open list, so that a path written any other way needs the token, and the pages of thalia-docs and its kept document, so that one written any other way goes on to the routes.

`target` still has its query. A whole plugin, given as `T.serve_with([health], ..)`:

<!--- group doccmd[all]: start -->

<!--- invisible-code-block: bend
import Base
import ezhttp@0.62.0.0/src/http.bend as Msg
-->

```bend
# answers /health itself, and puts a header on every other reply
def stamped(reply: Msg.Reply) -> Msg.Reply:
  match reply:
    case Msg.Torn{why}:
      Msg.Torn{why}
    case Msg.Reply{status, headers, body}:
      Msg.Reply{status, Msg.H{"X-Served-By", "demo"} <> headers, body}

def answered_or(
  health: Bool,
  next: Unit -> IO(Msg.Reply)
) -> IO(Msg.Reply):
  match health:
    case True{}:
      IO.pure(Msg.Reply,
        Msg.Reply{200, [Msg.H{"content-type", "text/plain"}], "up"})
    case False{}:
      IO.bind(Msg.Reply, Msg.Reply, next(Unit{}),
        reply => IO.pure(Msg.Reply, stamped(reply)))

def health(asked: Msg.Request, next: Unit -> IO(Msg.Reply)) -> IO(Msg.Reply):
  match asked:
    case Msg.Bad{_}:
      next(Unit{})
    case Msg.Request{_, target, _, _}:
      answered_or(String.eq(target, "/health"), next)
```

<!--- group doccmd[all]: end -->

These come with thalia:

| Plugin | |
| :-- | :-- |
| [thalia-auth](../libs/thalia-auth/) | asks for a bearer token before any route answers |
| [thalia-cors](../libs/thalia-cors/) | lets pages of other origins ask the API |
| [thalia-docs](../libs/thalia-docs/) | serves a page where a person reads the endpoints and tries them, and keeps the document of a large API |
| [thalia-log](../libs/thalia-log/) | writes a line for each request answered |

### Which route a request is for

`T.asked(routes())` is a function that says, without serving them, which route each of some requests is for. It takes a list of `(method, target)` pairs, as they were sent, and answers for each, in their order, the `id` of the route that `T.serve` would ask. None is a request that no route answers: a 404, a 405 or `/openapi.json`. `Some{""}` is a route that has no id of its own, as another has the same one. A plugin needs nothing of thalia's to take it: [thalia-auth](../libs/thalia-auth/docs/reference.md#open-by-route) opens routes by it.

<!--- group doccmd[all]: start -->

<!--- invisible-code-block: bend
import Base
import thalia@X.Y.Z.0/main.bend as T

def show_item(+id: U32) -> IO(T.Reply<U32>):
  IO.pure(T.Reply<U32>, T.Ok{id})

def routes() -> List<&1, T.Route()>:
  [T.get("/items/{id}", "show_item", "One item.",
    [T.path(T.field("id", T.whole()))], T.whole(), show_item)]
-->

```bend
# [Some{"show_item"}, None{}]
def told() -> List<&2, Maybe<&2, String>>:
  T.asked(routes())([("GET", "/items/7"), ("POST", "/nowhere")])
```

<!--- invisible-code-block: bend
law told_is:
  {told() == [Some{"show_item"}, None{}] : List<&2, Maybe<&2, String>>}
def told_is():
  {==}
-->

<!--- group doccmd[all]: end -->

## Example

[examples/demo](../examples/demo/main.bend) has an input in the path, the query, the headers and the body, behind ezhttp's server, and [test.bend](../examples/demo/test.bend) beside it [asks it without one](#testing). `T.serve` takes a body as the octets that arrived, which is what `http.serve_octets` hands on:

```bash
bend examples/demo/main.bend -o demo
./demo 8000
```

ezhttp refuses a request whose head is over 64 KiB with 431. A body may be of any size, unless the server is started with a limit, here 16 MiB; a larger one is answered 413 before thalia sees it:

<!--- group doccmd[all]: start -->

<!--- invisible-code-block: bend
import Base
import ezhttp@0.62.0.0/main.bend as Http
import ezhttp@0.62.0.0/src/http.bend as Msg
import ezhttp@0.62.0.0/src/server.bend as Server

def handle(_state: Unit, _req: Server.Raw) -> IO(Server.Answer):
  Server.server.text(Msg.Reply{200, [], "ok"})
-->

```bend
@unsafe def main() -> IO(Unit):
  Http.http.serve_forever_octets_within(~Unit, ~handle, Unit{}, "127.0.0.1", 8000, 0, 60000, 16777216)
```

<!--- group doccmd[all]: end -->

A server that strangers reach should have a body limit, such as the line above sets, for a refused body costs much more than its size. Every error is told, and each repeats the value it is about. Measured on a native build, one request at a time:

- 64 KiB of wrong values, as a list of texts that is given numbers, takes about a quarter of a second and 80 MB of memory, and 1 MiB of them about 3 seconds and 1.4 GB. The reply is about 50 times the body.
- A required field that is missing has the whole body as its input, once for each such field: 20 of them and a 1 MiB body make a reply of 21 MB, with 500 MB of memory.

On a server open to the public, set both: the `0` before `60000` is `max`, the most connections served at once, and with `0` nothing bounds it but the open-file limit, while each connection holds its head and its body in memory. Choose `max` and the body limit by what a connection can hold, which [ezhttp's reference](https://github.com/Emerging-Patterns/ezhttp/blob/main/docs/reference.md#a-server-open-to-the-public) says, and run the server under a memory limit that restarts it.

A program that names ezhttp or ezjson too takes the versions in [ez.toml](../ez.toml), so that the types agree: `ez add ezhttp@<version>`.

Shapes, fields and values are [ezschema](../libs/ezschema/)'s: what is declared with it, or for [ezsqlite](../libs/ezsqlite/), is taken here as it is, when all of them hold the same ezschema. Each package of this repository has tags of its own. To have them all from one commit, give each the same tag of thalia:

```bash
ez add Emerging-Patterns/thalia vX.Y.Z
ez add Emerging-Patterns/thalia vX.Y.Z --package ezsqlite
```

### An MCP server

With [thalia-mcp](../libs/thalia-mcp/) the routes of an API are the tools of an [MCP](https://modelcontextprotocol.io) server as well, on the same port under `/mcp`, so that a model can call what HTTP clients call. The tools come from the API's own `/openapi.json`, and a call is answered by the route itself, with the same checks and plugins. [Its example](../libs/thalia-mcp/examples/demo/main.bend) is a list of notes that both add to.

It goes around `T.serve`, not among its [plugins](#plugins), and thalia doesn't bring it: it is a package of its own.

## Benchmark

`nix run .#bench` measures thalia, behind ezhttp's server, beside other frameworks and writes the table in the README. GitHub [runs it once a day](../.github/workflows/bench.yml), and a release takes the latest table. It is [ezhttp's benchmark](https://github.com/Emerging-Patterns/ezhttp/blob/main/docs/reference.md#benchmark), with [bench/main.bend](../bench/main.bend) for thalia. thalia meets the specifications but for two payloads, by its [laws](#guarantees-and-limits): a member of the body that no input is for is refused, and `"2"` is taken for the whole number it says.

## Guarantees and limits

Each line is a file under [laws/](../laws/), or under [ezschema](../libs/ezschema/)'s, said for every shape, every list of routes and every request, and proven by the file of the same name under `proofs/` beside it (`bend PROOF.bend` prints `ALL PROOFS CHECK`).

| | Law |
| :-- | :-- |
| **What a handler gets** | |
| It runs only when every input fits, on exactly the values that were sent | [HandlersGetOnlyWhatFits](../laws/HandlersGetOnlyWhatFits.bend) |
| Bounds, names and numbers hold for each of them | [ReadValuesFit](../libs/ezschema/laws/ReadValuesFit.bend) |
| Each comes from its own name in its own place | [InputsComeFromTheirPlace](../laws/InputsComeFromTheirPlace.bend) |
| A missing optional is `None`, a missing default the default | [MissingInputs](../laws/MissingInputs.bend) |
| A text in a path or a query is read as the number it says | [TextsAreReadAsNumbers](../libs/ezschema/laws/TextsAreReadAsNumbers.bend) |
| Whole numbers go below 0 and never run over | [NumbersBelowZero](../libs/ezschema/laws/NumbersBelowZero.bend) |
| A number has a fraction only when it has one, however large its exponent | [LongNumbersAreWhole](../libs/ezschema/laws/LongNumbersAreWhole.bend) |
| **What a client is told** | |
| Everything that is wrong, and nothing when all fits | [WrongValuesAreTold](../libs/ezschema/laws/WrongValuesAreTold.bend) |
| In pydantic's words, all of it under `detail` | [ErrorsSayWhatIsWrong](../laws/ErrorsSayWhatIsWrong.bend), [its errors](../libs/ezschema/laws/ErrorsSayWhatIsWrong.bend) |
| A body is read only when it is labelled as JSON, else 415 | [OnlyJsonBodiesAreRead](../laws/OnlyJsonBodiesAreRead.bend), [what runs otherwise](../laws/HandlersGetOnlyWhatFits.bend) |
| Headers of a handler's are sent as given, or the answer is a 500 without them | [HandlersHeadersAreSent](../laws/HandlersHeadersAreSent.bend) |
| The document has the headers a route declares | [DocumentTellsTheHeaders](../laws/DocumentTellsTheHeaders.bend) |
| A body that is missing, no JSON or no object | [BodiesAreObjects](../laws/BodiesAreObjects.bend) |
| A member of the body that no input is for | [UnknownMembersRefused](../laws/UnknownMembersRefused.bend) |
| An input's name that comes twice in the body, or a field's in a record in it | [RepeatedNamesRefused](../laws/RepeatedNamesRefused.bend), [in records](../libs/ezschema/laws/RepeatedNamesAreRefused.bend) |
| A body read straight from its octets gives what reading it as a value first gives | [WalkedBodiesAreRead](../laws/WalkedBodiesAreRead.bend), [in records](../libs/ezschema/laws/WalkedIsReading.bend) |
| **What is answered** | |
| What is written and read again is the same value | [WrittenValuesReadBack](../libs/ezschema/laws/WrittenValuesReadBack.bend) |
| The JSON of each shape, word for word | [ValuesAreWrittenAsJson](../libs/ezschema/laws/ValuesAreWrittenAsJson.bend) |
| An answer that doesn't fit its shape is not sent, but 500 | [AnswersFitTheirShape](../laws/AnswersFitTheirShape.bend) |
| An answer or a default that is no JSON value is never written | [OnlyJsonIsSent](../laws/OnlyJsonIsSent.bend) |
| A handler stops at the first step that refuses | [StepsStopAtARefusal](../laws/StepsStopAtARefusal.bend) |
| What a route needs is read and refused before anything else of the request | [NeedsComeFirst](../laws/NeedsComeFirst.bend) |
| **Which route answers** | |
| The first with the path and the method; 405 exactly when the path is known under another method only, else 404 | [FirstRouteAnswers](../laws/FirstRouteAnswers.bend) |
| A 405 names the methods there are in `allow` | [AllowNamesTheMethods](../laws/AllowNamesTheMethods.bend) |
| A 204, a 205 and a 304 have no body; a status that no reply ends with is sent as 500 | [RepliesFitTheirStatus](../laws/RepliesFitTheirStatus.bend) |
| Paths match part by part, decoded after they are split | [PathsMatchPartByPart](../laws/PathsMatchPartByPart.bend) |
| An input in the path is always there and never empty | [PathInputsAreGiven](../laws/PathInputsAreGiven.bend) |
| HEAD is answered as GET | [HeadIsAnsweredAsGet](../laws/HeadIsAnsweredAsGet.bend) |
| **Plugins** | |
| They go around the answer in their order, and without any it is what `serve` answers | [PluginsGoAround](../laws/PluginsGoAround.bend) |
| **What compiles** | |
| A record has each value in the field it was named for | [RecordsFilledByName](../libs/ezschema/laws/RecordsFilledByName.bend) |
| A route's path, names, status and handler agree | [WrongRoutesDoNotCompile](../laws/WrongRoutesDoNotCompile.bend) |
| A route's declared refusals are each an error's status, once | [RefusalsAreTold](../laws/RefusalsAreTold.bend) |
| **The document** | |
| It holds the routes OpenAPI has a place for, and no others | [DocumentHoldsTheRoutes](../laws/DocumentHoldsTheRoutes.bend) |
| A group names its routes in it, and changes nothing else | [DocumentTellsTheGroups](../laws/DocumentTellsTheGroups.bend) |
| It has exactly a route's inputs, and says `required` of exactly those that are | [DocumentTellsTheInputs](../laws/DocumentTellsTheInputs.bend) |
| No name is in an object twice | [NamesComeOnce](../libs/ezschema/laws/NamesComeOnce.bend) |
| `T.asked` names the route that `serve` would ask, and no route for two that share an id | [AskedRouteIsTheOneThatAnswers](../laws/AskedRouteIsTheOneThatAnswers.bend) |
| It has the status and the schema of every answer | [DocumentTellsTheAnswers](../laws/DocumentTellsTheAnswers.bend) |
| It has each refusal a route declares, and is else the same | [RefusalsAreTold](../laws/RefusalsAreTold.bend) |
| The schema of each shape, word for word | [SchemasSayTheShapes](../libs/ezschema/laws/SchemasSayTheShapes.bend) |

Limits:

- One list literal holds about 240 routes, and a route takes 49 inputs with a
  default (`T.or`), and more of the others. Past that the build fails with
  `an arity over 247`, which is Bend's limit on what a function has at hand.
  More routes go in several lists, joined with `List.append`.
- A handler takes its inputs in the order they are declared. Two texts beside
  each other can be swapped there and still compile: Bend has no names for
  arguments to check.
- `one_of` gives a `String`. Its names are checked in every request and in every
  answer, not by the compiler.
- Two different shapes with one name: the document has the first.
- The document leaves out a route OpenAPI has no place for: the `*` of
  `OPTIONS *`, a method that is not GET, PUT, POST, DELETE, OPTIONS, PATCH or
  TRACE in capitals. It is answered all the same, except HEAD, which is asked as
  GET.
- So a route of the method `HEAD` is never asked: a HEAD gets what the path's
  GET route answers, with or without one. On a path with no GET route it makes
  405s whose `allow` names HEAD, a method that is refused too.
- When two routes have one name for programs, the document gives it to the
  first and leaves `operationId` off the others.
- Paths that differ only in the names of their inputs, such as `/users/{id}`
  and `/users/{name}`, are one path in the document, under the names of the
  route declared first. A 422 of another such route still says its own name in
  `loc`.
- A handler's own refusals, such as its 404, are in the document only when the
  route [declares them](#refusals-in-the-document), and nothing checks that the
  handler keeps to them.
- An input in the query, the headers or the cookies is a single value or a list
  of them. A body is a JSON object. There are no forms or streams.
- Each header line is one value: one that holds several with commas between them
  isn't split.
