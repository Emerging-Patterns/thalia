# thalia: a web framework for JSON APIs. An endpoint is a typed function, and
# its route says what it takes and what it answers: thalia parses and validates
# the inputs, sends what the function returns as JSON, and generates the OpenAPI
# document at /openapi.json.
#
#   def echoed() -> T.Shape():
#     T.named("Echo", T.record([
#       T.field("text", T.text()),
#       T.needed("length", "in characters", T.whole())]))
#
#   def routes() -> List<&1, T.Route()>:
#     [T.get("/echo/{text}", "echo", "The text back.",
#       [T.path(T.field("text", T.text())),
#         T.query(T.or("times", "how many times", T.between(1, 10), 1))],
#       echoed(), +text => +times => ...)]    # IO(T.Reply<T.Of(echoed())>)
#
#   T.serve("demo", "1.0", routes(), method, target, headers, body)
#
# A request that doesn't fit never gets to its handler, and a handler that
# doesn't fit its route doesn't compile. This file is the whole public
# interface; everything under src/ is internal.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.54.0.0/src/http.bend as Http
import ezhttp@0.54.0.0/src/qs.bend as Qs
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc5e55043351cdf0f8efa120da1a9b207/main.bend as E
import 0xc5e55043351cdf0f8efa120da1a9b207/src/number.bend as N
import 0xc5e55043351cdf0f8efa120da1a9b207/src/shape.bend as S
import 0xc5e55043351cdf0f8efa120da1a9b207/src/check.bend as Check
import 0xc5e55043351cdf0f8efa120da1a9b207/src/sure.bend as Sure
import ./src/input.bend as I
import ./src/media.bend as Media
import ./src/declared.bend as Declared
import ./src/document.bend as D
import ./src/headers.bend as Headers
import ./src/plugin.bend as P
import ./src/route.bend as R
import ./src/value.bend as V

# --- what a value may be ---

# what a value may be
def Shape() -> Data:  # noqa: L001 ezschema's
  E.Shape()

# the type of a shape's values: `T.Of(echoed())`
def Of(shape: S.Shape) -> Data:  # noqa: L001 ezschema's
  E.Of(shape)

# a text
def text() -> S.Shape:  # noqa: L001 ezschema's
  E.text()

# one of these texts
def one_of(names: List<&2, String>) -> S.Shape:  # noqa: L001 ezschema's
  E.one_of(names)

# a text of `low` to `high` characters: `T.text.between(1, 200)`
def text.between(low: U32, high: U32) -> S.Shape:
  E.text.between(low, high)

# a text that is an RFC 3339 date-time
def date_time() -> S.Shape:  # noqa: L001 ezschema's
  E.date_time()

# a whole number, 0 to 4294967295
def whole() -> S.Shape:  # noqa: L001 ezschema's
  E.whole()

# a whole number from `low` to `high`
def between(low: U32, high: U32) -> S.Shape:  # noqa: L001 ezschema's
  E.between(low, high)

# a whole number below 0 too: 4294967295 at most either side
def integer() -> S.Shape:  # noqa: L001 ezschema's
  E.integer()

# a whole number from `low` to `high`: `T.integer.between(T.minus(10), T.plus(10))`
def integer.between(low: N.Int, high: N.Int) -> S.Shape:
  E.integer.between(low, high)

# a number, by its decimal digits
def decimal() -> S.Shape:  # noqa: L001 ezschema's
  E.decimal()

# true or false
def flag() -> S.Shape:  # noqa: L001 ezschema's
  E.flag()

# a list of these
def list(of: S.Shape) -> S.Shape:  # noqa: L001 ezschema's
  E.list(of)

# one of these, or null
def nullable(of: S.Shape) -> S.Shape:  # noqa: L001 ezschema's
  E.nullable(of)

# a shape the document describes once, by name
def named(name: String, of: S.Shape) -> S.Shape:  # noqa: L001 ezschema's
  E.named(name, of)

# an object of any members
def object() -> S.Shape:  # noqa: L001 ezschema's
  E.object()

# any value at all
def any() -> S.Shape:  # noqa: L001 ezschema's
  E.any()

# an object with these fields
def record(fields: List<&2, S.Field>) -> S.Shape:
  E.record(fields)

# --- fields ---

# a field of a record, or an input
def Field() -> Data:  # noqa: L001 ezschema's
  E.Field()

# a field that has to be there; `says` is what the document has of it
def needed(name: String, says: String, shape: S.Shape) -> S.Field:  # noqa: L001 ezschema's
  E.needed(name, says, shape)

# a field whose name says it all
def field(name: String, shape: S.Shape) -> S.Field:  # noqa: L001 ezschema's
  E.field(name, shape)

# a field that may be missing or null, a Maybe
def optional(name: String, says: String, shape: S.Shape) -> S.Field:  # noqa: L001 ezschema's
  E.optional(name, says, shape)

# a field that `value` stands in for when it is missing
def or(  # noqa: L001 ezschema's
  name: String,
  says: String,
  +shape: S.Shape,
  value: S.Of(shape)
) -> S.Field:
  E.or(name, says, shape, value)

# --- values ---

# the value of a record, each field after its name and in the order they are
# declared: `T.make(echoed())("text", "hi", "length", 2)`. Another name, one too
# many or too few, or a value of another type doesn't compile
def make(+shape: S.Shape) -> S.Makes(shape, S.Of(shape)):  # noqa: L001 ezschema's
  E.make(shape)

# a value as JSON
def json(+shape: S.Shape, value: S.Of(shape)) -> Value.Json:  # noqa: L001 ezschema's
  E.json(shape, value)

# a number by its decimal digits
def Decimal() -> Data:  # noqa: L001 ezschema's
  E.Decimal()

# the number with these digits: `T.digits("12.40")`
def digits(txt: String) -> S.Decimal:  # noqa: L001 ezschema's
  E.digits(txt)

# a number's digits
def digits.of(number: S.Decimal) -> String:
  E.digits.of(number)

# a whole number that may be below 0
def Int() -> Data:  # noqa: L001 ezschema's
  E.Int()

# this far above 0
def plus(size: U32) -> N.Int:  # noqa: L001 ezschema's
  E.plus(size)

# this far below 0
def minus(size: U32) -> N.Int:  # noqa: L001 ezschema's
  E.minus(size)

# how far a whole number is from 0
def size(number: N.Int) -> U32:  # noqa: L001 ezschema's
  E.size(number)

# whether a whole number is below 0
def is_below(number: N.Int) -> Bool:  # noqa: L001 ezschema's
  E.is_below(number)

# whether the first whole number is less than the second
def is_less(one: N.Int, two: N.Int) -> Bool:  # noqa: L001 ezschema's
  E.is_less(one, two)

# --- inputs ---

# an input of a route
def Input() -> Data:  # noqa: L001 re-export of the type I.Input
  I.Input

# a part of the path: `{name}` in the route's
def path(field: S.Field) -> I.Input:  # noqa: L001 the I.Input constructor
  I.Input{I.Path{}, field}

# a name in the query
def query(field: S.Field) -> I.Input:  # noqa: L001 the I.Input constructor
  I.Input{I.Query{}, field}

# a header, its name in any letters
def header(field: S.Field) -> I.Input:  # noqa: L001 the I.Input constructor
  I.Input{I.Header{}, field}

# a cookie, by its name, letter for letter
def cookie(field: S.Field) -> I.Input:  # noqa: L001 the I.Input constructor
  I.Input{I.Cookie{}, field}

# a member of the JSON object the request has for a body
def body(field: S.Field) -> I.Input:  # noqa: L001 the I.Input constructor
  I.Input{I.Body{}, field}

# --- answers ---

# a handler's answer, or the status and the reason there is none
type Reply<-A: Data> is Data:
  Ok{value: A}
  No{status: U32, why: String}
  Headed{headers: List<&2, Headers.Field()>, reply: Reply<A>}

# a reply with these headers on it, a refusal too:
# `T.with_headers(Note, [("Location", "/notes/7")], T.Ok{note})`
def with_headers(
  -A: Data,
  headers: List<&2, Headers.Field()>,
  reply: Reply<A>
) -> Reply<A>:
  Headed{headers, reply}

def then.on(
  -A: Data,
  -B: Data,
  got: Reply<A>,
  go: A -> IO(Reply<B>)
) -> IO(Reply<B>):
  match got:
    case No{status, why}:
      IO.pure(Reply<B>, No{status, why})
    case Ok{value}:
      go(value)
    case Headed{headers, reply}:
      IO.bind(Reply<B>, Reply<B>, then.on(A, B, reply, go),
        later => IO.pure(Reply<B>, Headed{headers, later}))

# the next step of a handler, unless this one was refused
def then(
  -A: Data,
  -B: Data,
  act: IO(Reply<A>),
  go: A -> IO(Reply<B>)
) -> IO(Reply<B>):
  IO.bind(Reply<A>, Reply<B>, act, got => then.on(A, B, got, go))

# an answer read on
def reading(
  -A: Data,
  -B: Data,
  act: IO(Reply<A>),
  read: A -> Reply<B>
) -> IO(Reply<B>):
  then(A, B, act, value => IO.pure(Reply<B>, read(value)))

# --- what a route does ---

# an answer that is read as its shape is sent; one that isn't is not
def sent(
  -A: Data,
  +status: U32,
  +answer: Value.Json,
  read: Check.Read<A>
) -> R.Said:
  match read:
    case Check.Good{_}:
      R.Said{status, answer}
    case Check.Wrong{errors}:
      R.Said{500, R.detail(Json.arr(errors))}

# an answer in JSON, held against its shape unless every value there is fits it
def held(
  sure: Bool,
  +status: U32,
  +answer: S.Shape,
  +sends: Value.Json
) -> R.Said:
  match sure:
    case True{}:
      R.Said{status, sends}
    case False{}:
      sent(List<&2, S.Of(answer)>, status, sends,
        Check.read(answer, [Check.At{[Json.str("response")], sends}]))

# what `held` says of an answer in JSON, when it is a JSON value at all
def judged(
  whole: Bool,
  +status: U32,
  +answer: S.Shape,
  +sends: Value.Json
) -> R.Said:
  match whole:
    case True{}:
      held(Sure.sure(answer), status, answer, sends)
    case False{}:
      R.Said{500, R.detail(Json.arr([Check.wrong("json_type",
        [Json.str("response")], "Input should be a JSON value", Json.null(),
        Nil{})]))}

# the answer a handler's value is, under this status when it fits its shape
def answered(+status: U32, +answer: S.Shape, value: S.Of(answer)) -> R.Said:
  +sends = S.json(answer, value)
  judged(V.fit(V.loose(answer), sends), status, answer, sends)

# the same ready for headers, unless it was made a 500: it was asked for under
# 0, which is no status
def settled(+status: U32, got: R.Said) -> R.Said:
  match got:
    case R.Headed{had, code, body}:
      R.Headed{had, code, body}
    case R.Said{+code, +body}:
      Bool.pick(R.Said, U32.is_eq(code, 0), R.Headed{Nil{}, status, body},
        R.Said{code, body})

# an answer with these headers before those it has; a 500 of thalia's has none
def worn(headers: List<&2, Headers.Field()>, got: R.Said) -> R.Said:
  match got:
    case R.Headed{had, code, body}:
      R.Headed{List.append(&2, Headers.Field(), headers, had), code, body}
    case R.Said{code, body}:
      R.Said{code, body}

# a reply that headers were put on
def carried(
  +status: U32,
  +answer: S.Shape,
  reply: Reply<S.Of(answer)>
) -> R.Said:
  match reply:
    case Ok{value}:
      settled(status, answered(0, answer, value))
    case No{refused, why}:
      R.Headed{Nil{}, refused, R.detail(Json.str(why))}
    case Headed{headers, inner}:
      worn(headers, carried(status, answer, inner))

# a handler's answer in JSON, when it fits its shape
def said(+status: U32, +answer: S.Shape, reply: Reply<S.Of(answer)>) -> R.Said:
  match reply:
    case Ok{value}:
      answered(status, answer, value)
    case No{status, why}:
      R.Said{status, R.detail(Json.str(why))}
    case Headed{headers, inner}:
      worn(headers, carried(status, answer, inner))

# what a handler answers to inputs that all fit, or all that is wrong with them
def run(
  +inputs: List<&2, I.Input>,
  +status: U32,
  +answer: S.Shape,
  handler: I.Takes(inputs, IO(Reply<S.Of(answer)>)),
  given: Check.Read<I.Given(inputs)>
) -> IO(R.Said):
  match given:
    case Check.Wrong{errors}:
      IO.pure(R.Said, R.Said{422, R.detail(Json.arr(errors))})
    case Check.Good{values}:
      IO.bind(Reply<S.Of(answer)>, R.Said,
        I.run(inputs, IO(Reply<S.Of(answer)>), handler, values),
        reply => IO.pure(R.Said, said(status, answer, reply)))

# a request whose body says it is no JSON is answered 415, and nothing of it is
# read
def on.labelled(
  refused: Bool,
  +inputs: List<&2, I.Input>,
  +status: U32,
  +answer: S.Shape,
  handler: I.Takes(inputs, IO(Reply<S.Of(answer)>)),
  asked: R.Asked
) -> IO(R.Said):
  match refused:
    case True{}:
      IO.pure(R.Said, R.Said{415,
        R.detail(Json.str("Send the body with Content-Type: application/json"))})
    case False{}:
      R.Asked{path, query, headers, body} = asked
      run(inputs, status, answer, handler,
        I.given(inputs, path, query, headers, body))

# the same, once the headers were looked through
def on.checked(
  found: List<&2, Http.Header> & Bool,
  +inputs: List<&2, I.Input>,
  +status: U32,
  +answer: S.Shape,
  handler: I.Takes(inputs, IO(Reply<S.Of(answer)>)),
  path: List<&2, Qs.Kv()>,
  query: List<&2, Qs.Kv()>,
  body: Bytes.Bytes
) -> IO(R.Said):
  (headers, refused) = found
  on.labelled(refused, inputs, status, answer, handler,
    R.Asked{path, query, headers, body})

# what a route does with a request
def on(
  +inputs: List<&2, I.Input>,
  +status: U32,
  +answer: S.Shape,
  handler: I.Takes(inputs, IO(Reply<S.Of(answer)>)),
  asked: R.Asked
) -> IO(R.Said):
  R.Asked{path, query, headers, body} = asked
  Bytes.Bytes{+len, words} = body
  on.checked(Media.checked(I.body.any(inputs), len, headers), inputs, status,
    answer, handler, path, query, Bytes.Bytes{len, words})

# --- routes ---

# a route: a method, a path, and what is done
def Route() -> Type:  # noqa: L001 re-export of the type R.Route
  R.Route

# nothing is of this type: the compiler shows it, with the reason, for a route
# that is not declared right
type RouteDeclaredWrong<-why: String> is Data:

# the type of a route's handler: a function of its inputs
def Handler(
  trouble: Maybe<&2, String>,
  inputs: List<&2, I.Input>,
  answer: S.Shape
) -> Type:
  match trouble:
    case None{}:
      I.Takes(inputs, IO(Reply<S.Of(answer)>))
    case Some{why}:
      RouteDeclaredWrong<why>

# what follows from a route that is declared wrong: there is none
def never(-A: Type, -why: String, none: RouteDeclaredWrong<why>) -> A:
  match none:

# what a route of these inputs does, when it is declared right
def does(
  trouble: Maybe<&2, String>,
  +inputs: List<&2, I.Input>,
  +status: U32,
  +answer: S.Shape,
  handler: Handler(trouble, inputs, answer)
) -> R.Asked -> IO(R.Said):
  match trouble:
    case None{}:
      asked => on(inputs, status, answer, handler, asked)
    case Some{+why}:
      never(R.Asked -> IO(R.Said), why, handler)

# a route. `id` is its operationId, `says` is its description in the document and
# `status` is that of an answer. The compiler has seen that it is declared
# right, so that is only gone through again for the route that is asked: a
# server makes all its routes for every request
def route(
  verb: String,
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +status: U32,
  +answer: S.Shape,
  handler: Handler(Declared.refused(status, path, inputs, answer), inputs, answer)
) -> R.Route:
  R.Route{D.Doc{verb, path, id, says, inputs, status, answer, [], []},
    asked => does(Declared.refused(status, path, inputs, answer), inputs,
      status, answer, handler)(asked)}

# a GET that answers 200
def get(
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape,
  handler: Handler(Declared.trouble(path, inputs, answer), inputs, answer)
) -> R.Route:
  route("GET", path, id, says, inputs, 200, answer, handler)

# a POST that answers 200
def post(
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape,
  handler: Handler(Declared.trouble(path, inputs, answer), inputs, answer)
) -> R.Route:
  route("POST", path, id, says, inputs, 200, answer, handler)

# a PUT that answers 200
def put(
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape,
  handler: Handler(Declared.trouble(path, inputs, answer), inputs, answer)
) -> R.Route:
  route("PUT", path, id, says, inputs, 200, answer, handler)

# a PATCH that answers 200
def patch(
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape,
  handler: Handler(Declared.trouble(path, inputs, answer), inputs, answer)
) -> R.Route:
  route("PATCH", path, id, says, inputs, 200, answer, handler)

# a DELETE that answers 204, which has no body: so it takes no shape, and its
# handler answers `T.Ok{Unit{}}`
def delete(
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  handler: Handler(Declared.trouble(path, inputs, record([])), inputs, record([]))
) -> R.Route:
  route("DELETE", path, id, says, inputs, 204, record([]), handler)

# --- a route's own refusals ---

# a refusal a route says it has: its status and what the document says of it
def Refusal() -> Data:
  Declared.Refusal()

# nothing a route can be: the compiler shows it, with the reason, for refusals
# that are not declared right
type RefusalsDeclaredWrong<-why: String> is Type:
  RefusalsDeclaredWrong{}

# a route, when there is no trouble with its refusals
def Refusing(trouble: Maybe<&2, String>) -> Type:
  match trouble:
    case None{}:
      R.Route
    case Some{why}:
      RefusalsDeclaredWrong<why>

# what is wrong with these refusals beside those a route has already
def wrongly(
  refused: List<&2, Declared.Refusal()>,
  doc: D.Doc
) -> Maybe<&2, String>:
  match doc:
    case D.Doc{_, _, _, _, inputs, status, _, had, sends}:
      Declared.misrefused(List.append(&2, Declared.Refusal(), had, refused),
        status, inputs)

# what is told of a route, with these refusals after those it has
def telling(doc: D.Doc, refused: List<&2, Declared.Refusal()>) -> D.Doc:
  match doc:
    case D.Doc{verb, path, id, says, inputs, status, answer, had, sends}:
      D.Doc{verb, path, id, says, inputs, status, answer,
        List.append(&2, Declared.Refusal(), had, refused), sends}

# a route that says these refusals too, when there is no trouble
def declaring(
  trouble: Maybe<&2, String>,
  refused: List<&2, Declared.Refusal()>,
  doc: D.Doc,
  run: R.Asked -> IO(R.Said)
) -> Refusing(trouble):
  match trouble:
    case None{}:
      R.Route{telling(doc, refused), run}
    case Some{_}:
      RefusalsDeclaredWrong{}

# the type of `refuses`: a route, unless its refusals are declared wrong
def Refused(refused: List<&2, Declared.Refusal()>, route: R.Route) -> Type:
  match route:
    case R.Route{doc, _}:
      Refusing(wrongly(refused, doc))
    case R.Never{gone, _}:
      match gone:

# a route whose refusals of its own the document tells of, each a status and
# what is said of it:
# `T.refuses([(404, "No such note.")], T.get(..))`
def refuses(
  +refused: List<&2, Refusal()>,
  route: R.Route
) -> Refused(refused, route):
  match route:
    case R.Route{+doc, run}:
      declaring(wrongly(refused, doc), refused, doc, run)
    case R.Never{gone, _}:
      match gone:

# --- the headers of a route's answers ---

# a header a route says an answer of its has
def Sent() -> Data:
  Declared.Sent()

# nothing a route can be: the compiler shows it, with the reason, for headers
# that are not declared right
type HeadersDeclaredWrong<-why: String> is Type:
  HeadersDeclaredWrong{}

# a route, when there is no trouble with its headers
def Sending(trouble: Maybe<&2, String>) -> Type:
  match trouble:
    case None{}:
      R.Route
    case Some{why}:
      HeadersDeclaredWrong<why>

# the headers a route has declared and these after them
def heading(doc: D.Doc, sends: List<&2, Declared.Sent()>) -> D.Doc:
  match doc:
    case D.Doc{verb, path, id, says, inputs, status, answer, refused, had}:
      D.Doc{verb, path, id, says, inputs, status, answer, refused,
        List.append(&2, Declared.Sent(), had, sends)}

# what is wrong with these headers beside those a route has already
def misheaded(
  sends: List<&2, Declared.Sent()>,
  doc: D.Doc
) -> Maybe<&2, String>:
  match doc:
    case D.Doc{_, _, _, _, _, _, _, _, had}:
      Declared.missent(List.append(&2, Declared.Sent(), had, sends))

# a route that says these headers too, when there is no trouble
def noting(
  trouble: Maybe<&2, String>,
  sends: List<&2, Declared.Sent()>,
  doc: D.Doc,
  run: R.Asked -> IO(R.Said)
) -> Sending(trouble):
  match trouble:
    case None{}:
      R.Route{heading(doc, sends), run}
    case Some{_}:
      HeadersDeclaredWrong{}

# the type of `sends`: a route, unless its headers are declared wrong
def Declaring(sends: List<&2, Declared.Sent()>, route: R.Route) -> Type:
  match route:
    case R.Route{doc, _}:
      Sending(misheaded(sends, doc))
    case R.Never{gone, _}:
      match gone:

# a route whose answers' headers the document tells of, each a status, a name
# and what is said of it:
# `T.sends([(201, "Location", "Where the note is.")], T.post(..))`
def sends(
  +sends: List<&2, Sent()>,
  route: R.Route
) -> Declaring(sends, route):
  match route:
    case R.Route{+doc, run}:
      noting(misheaded(sends, doc), sends, doc, run)
    case R.Never{gone, _}:
      match gone:

# what these routes, and the document of them at /openapi.json, answer to a
# request, whose body is the octets that arrived
def serve(  # noqa: L001 re-export of R.serve
  title: String,
  version: String,
  routes: List<&1, R.Route>,
  method: String,
  target: String,
  headers: List<&2, Http.Header>,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  R.serve(title, version, routes, method, target, headers, body)

# --- plugins ---

# what goes around the answering of a request: it is given the request, but for
# its body, and what answers it
def Plugin() -> Type:  # noqa: L001 re-export of P.Plugin
  P.Plugin()

# as `serve`, with these plugins around it, the first one outermost
def serve_with(
  plugins: List<&1, P.Plugin()>,
  title: String,
  version: String,
  routes: List<&1, R.Route>,
  +method: String,
  +target: String,
  +headers: List<&2, Http.Header>,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  P.around(plugins, Http.Request{method, target, headers, ""},
    _u => R.serve(title, version, routes, method, target, headers, body))
