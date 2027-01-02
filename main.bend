# thalia: a web framework for JSON APIs whose endpoints are typed functions.
#
# An endpoint's route says what it takes and what it answers: thalia parses and
# validates the inputs, sends what the function returns as JSON, and generates
# the OpenAPI document at /openapi.json.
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
# `route_for` is a route whose handler also gets something worked out from the
# request first, such as who asks: see `Needs`.
#
# A request that doesn't fit never gets to its handler, and a handler that
# doesn't fit its route doesn't compile. This file is the whole public
# interface; everything under src/ is internal.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x0dcd635e47a96b010e60ca265118e226/main.bend as E
import 0x0dcd635e47a96b010e60ca265118e226/src/number.bend as N
import 0x0dcd635e47a96b010e60ca265118e226/src/shape.bend as S
import 0x0dcd635e47a96b010e60ca265118e226/src/flat.bend as Flat
import 0x0dcd635e47a96b010e60ca265118e226/src/check.bend as Check
import 0x0dcd635e47a96b010e60ca265118e226/src/sure.bend as Sure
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

# an object whose names are not known beforehand, with values of one shape
def map(of: S.Shape) -> S.Shape:  # noqa: L001 ezschema's
  E.map(of)

# an object of any members
def object() -> S.Shape:  # noqa: L001 ezschema's
  E.object()

# any value at all
def any() -> S.Shape:  # noqa: L001 ezschema's
  E.any()

# an object with these fields
def record(fields: List<&2, S.Field>) -> S.Shape:
  E.record(fields)

# an object with these fields and no other, wherever it stands
def record.strict(fields: List<&2, S.Field>) -> S.Shape:
  E.record.strict(fields)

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

# a field that may be left out, a Maybe, but that is never read from a null
def omittable(name: String, says: String, shape: S.Shape) -> S.Field:  # noqa: L001 ezschema's
  E.omittable(name, says, shape)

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

# one thing that is wrong: its kind, such as `missing`, where, such as
# `["body", "email"]`, and what a person is told
type Problem is Data:
  Problem{kind: String, loc: List<&2, String>, msg: String}

# why there is no answer: one reason, or all that is wrong
type Why is Data:
  Reason{text: String}
  Problems{problems: List<&2, Problem>}

# a handler's answer, or the status and the reason there is none
type Reply<-A: Data> is Data:
  Ok{value: A}
  No{status: U32, why: String}
  Wrong{status: U32, problems: List<&2, Problem>}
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
    case Wrong{status, problems}:
      IO.pure(Reply<B>, Wrong{status, problems})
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
      R.Refused{500, Json.arr(errors)}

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
        Flat.read(answer, [Check.At{[Json.str("response")], sends}]))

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
      R.Refused{500, Json.arr([Check.wrong("json_type",
        [Json.str("response")], "Input should be a JSON value", Json.null(),
        Nil{})])}

# the answer a handler's value is, under this status when it fits its shape
def answered(+status: U32, +answer: S.Shape, value: S.Of(answer)) -> R.Said:
  +sends = Flat.json(answer, value)
  judged(V.fit(V.loose(answer), sends), status, answer, sends)

# the same ready for headers, unless it was made a 500: it was asked for under
# 0, which is no status
def settled(+status: U32, got: R.Said) -> R.Said:
  match got:
    case R.Headed{had, code, body}:
      R.Headed{had, code, body}
    case R.Turned{had, code, why}:
      R.Turned{had, code, why}
    case R.Refused{code, why}:
      R.Refused{code, why}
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
    case R.Turned{had, code, why}:
      R.Turned{List.append(&2, Headers.Field(), headers, had), code, why}
    case R.Refused{code, why}:
      R.Refused{code, why}

# a problem as a 422 writes one, of a handler's own
def entry(problem: Problem) -> Value.Json:
  match problem:
    case Problem{kind, loc, msg}:
      Json.obj([("type", Json.str(kind)),
        ("loc", Json.arr_of(~String, ~Json.str, loc)), ("msg", Json.str(msg)),
        ("input", Json.null())])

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
      R.Turned{Nil{}, refused, Json.str(why)}
    case Wrong{refused, problems}:
      R.Turned{Nil{}, refused, Json.arr_of(~Problem, ~entry, problems)}
    case Headed{headers, inner}:
      worn(headers, carried(status, answer, inner))

# a handler's answer in JSON, when it fits its shape
def said(+status: U32, +answer: S.Shape, reply: Reply<S.Of(answer)>) -> R.Said:
  match reply:
    case Ok{value}:
      answered(status, answer, value)
    case No{status, why}:
      R.Refused{status, Json.str(why)}
    case Wrong{status, problems}:
      R.Refused{status, Json.arr_of(~Problem, ~entry, problems)}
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
      IO.pure(R.Said, R.Refused{422, Json.arr(errors)})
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
      IO.pure(R.Said, R.Refused{415,
        Json.str("Send the body with Content-Type: application/json")})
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

# a route: a method, a path, and what is done. One declared wrong is no
# `Route()`: its type says why
def Route() -> Type:
  R.Route<R.Sound{}>

# how a route is declared, by what is wrong with its path, inputs or status
def routed(trouble: Maybe<&2, String>) -> R.Declaration:
  match trouble:
    case None{}:
      R.Sound{}
    case Some{why}:
      R.RouteDeclaredWrong{why}

# a route. `id` is its operationId, `says` is its description in the document and
# `status` is that of an answer. That it is declared right is part of its type,
# which the compiler works out: a server, which makes all its routes for every
# request, doesn't
def route(
  verb: String,
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +status: U32,
  +answer: S.Shape,
  handler: I.Takes(inputs, IO(Reply<S.Of(answer)>))
) -> R.Route<routed(Declared.refused(status, path, inputs, answer))>:
  R.Route{verb, path, _u =>
    (R.About{id, says, inputs, status, answer, [], [], ""},
      asked => on(inputs, status, answer, handler, asked))}

# a GET that answers 200
def get(
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape,
  handler: I.Takes(inputs, IO(Reply<S.Of(answer)>))
) -> R.Route<routed(Declared.trouble(path, inputs, answer))>:
  route("GET", path, id, says, inputs, 200, answer, handler)

# a POST that answers 200
def post(
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape,
  handler: I.Takes(inputs, IO(Reply<S.Of(answer)>))
) -> R.Route<routed(Declared.trouble(path, inputs, answer))>:
  route("POST", path, id, says, inputs, 200, answer, handler)

# a PUT that answers 200
def put(
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape,
  handler: I.Takes(inputs, IO(Reply<S.Of(answer)>))
) -> R.Route<routed(Declared.trouble(path, inputs, answer))>:
  route("PUT", path, id, says, inputs, 200, answer, handler)

# a PATCH that answers 200
def patch(
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape,
  handler: I.Takes(inputs, IO(Reply<S.Of(answer)>))
) -> R.Route<routed(Declared.trouble(path, inputs, answer))>:
  route("PATCH", path, id, says, inputs, 200, answer, handler)

# a DELETE that answers 204, which has no body: so it takes no shape, and its
# handler answers `T.Ok{Unit{}}`
def delete(
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  handler: I.Takes(inputs, IO(Reply<S.Of(record([]))>))
) -> R.Route<routed(Declared.trouble(path, inputs, record([])))>:
  route("DELETE", path, id, says, inputs, 204, record([]), handler)

# --- routes that need something of a request first ---

# something a route's handler needs, worked out from a request before the route
# looks at it: the inputs it is read from (query, header and cookie ones), the
# refusal when one of them is missing or doesn't fit, or a header of theirs comes
# twice, the other refusals `find` gives, and `find`, which gets the inputs as a
# handler does and answers with the value or a refusal. A refusal is sent with the headers put on it; headers
# put on a value are not sent
type Needs<-A: Data> is Type:
  Needs{inputs: List<&2, I.Input>, missing: Declared.Refusal(),
    others: List<&2, Declared.Refusal()>,
    find: I.Takes(inputs, IO(Reply<A>))}

# what `find` said: the handler runs on a value, and a refusal is the answer
def found(
  -A: Data,
  got: Reply<A>,
  headers: List<&2, Headers.Field()>,
  next: A -> IO(R.Said)
) -> IO(R.Said):
  match got:
    case No{status, why}:
      IO.pure(R.Said, R.Turned{headers, status, Json.str(why)})
    case Wrong{status, problems}:
      IO.pure(R.Said, R.Turned{headers, status,
        Json.arr_of(~Problem, ~entry, problems)})
    case Ok{value}:
      next(value)
    case Headed{more, reply}:
      found(A, reply, List.append(&2, Headers.Field(), headers, more), next)  # noqa: U004 a few

# the need's refusal for inputs that aren't there as they should be
def unread(missing: Declared.Refusal()) -> IO(R.Said):
  (status, why) = missing
  IO.pure(R.Said, R.Refused{status, Json.str(why)})

# `find` on the need's inputs, unless a header of theirs came twice or they
# don't all fit
def met(
  -A: Data,
  inputs: List<&2, I.Input>,
  missing: Declared.Refusal(),
  find: I.Takes(inputs, IO(Reply<A>)),
  doubled: Bool,
  given: Check.Read<I.Given(inputs)>,
  next: A -> IO(R.Said)
) -> IO(R.Said):
  match doubled given:
    case True{} _:
      unread(missing)
    case False{} Check.Wrong{_}:
      unread(missing)
    case False{} Check.Good{values}:
      IO.bind(Reply<A>, R.Said, I.run(inputs, IO(Reply<A>), find, values),
        got => found(A, got, Nil{}, next))

# a request once what a route needs of it is found; the body is left as it came
def needing(
  -A: Data,
  +inputs: List<&2, I.Input>,
  missing: Declared.Refusal(),
  find: I.Takes(inputs, IO(Reply<A>)),
  asked: R.Asked,
  next: A -> R.Asked -> IO(R.Said)
) -> IO(R.Said):
  R.Asked{+path, +query, +headers, body} = asked
  met(A, inputs, missing, find, I.twice(inputs, headers),
    I.given(inputs, path, query, headers, Bytes.from_string("")),
    value => next(value, R.Asked{path, query, headers, body}))

# the first of two things that are wrong
def first_wrong(
  one: Maybe<&2, String>,
  two: Maybe<&2, String>
) -> Maybe<&2, String>:
  match one:
    case None{}:
      two
    case Some{why}:
      Some{why}

# what is wrong with where a need's inputs are
def misplaced(body: Bool) -> Maybe<&2, String>:
  match body:
    case True{}:
      Some{"a need's input is in the body, which is the route's to read"}
    case False{}:
      None{}

# what is wrong with a route that has this need: with the route as it is
# without one, with the need's inputs alone, with both together, or with the
# refusals
def unfit(
  +needed: List<&2, I.Input>,
  refused: List<&2, Declared.Refusal()>,
  +status: U32,
  +path: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape
) -> Maybe<&2, String>:
  +all = List.append(&2, I.Input, needed, inputs)
  first_wrong(Declared.refused(status, path, inputs, answer),
    first_wrong(misplaced(I.body.any(needed)),
      first_wrong(Declared.trouble("/", needed, E.record([])),
        first_wrong(Declared.trouble(path, all, answer),
          Declared.misrefused(refused, status, all)))))

# how a route with a need is declared
def Needing(
  -A: Data,
  need: Needs<A>,
  status: U32,
  path: String,
  inputs: List<&2, I.Input>,
  answer: S.Shape
) -> R.Declaration:
  match need:
    case Needs{needed, missing, others, _}:
      routed(unfit(needed, missing <> others, status, path, inputs, answer))

# a route whose handler first gets what `need` finds in the request. The need's
# refusal comes before the route's own inputs are looked at. The document tells
# of the need's inputs and refusals on the route:
# `T.route_for(User, signed_in(), "GET", "/me", "me", "Who you are.", [], 200,
#   T.text(), user => me(user))`
def route_for(  # noqa: S009 what `route` takes, and the need
  -A: Data,
  need: Needs<A>,
  verb: String,
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +status: U32,
  +answer: S.Shape,
  handler: @+value: A -> I.Takes(inputs, IO(Reply<S.Of(answer)>))
) -> R.Route<Needing(A, need, status, path, inputs, answer)>:
  match need:
    case Needs{+needed, +missing, others, find}:
      R.Route{verb, path, _u =>
        (R.About{id, says, List.append(&2, I.Input, needed, inputs), status,
            answer, missing <> others, [], ""},
          asked => needing(A, needed, missing, find, asked,
            value => rest => on(inputs, status, answer, handler(value), rest)))}

# --- a route's own refusals ---

# a refusal a route says it has: its status and what the document says of it
def Refusal() -> Data:
  Declared.Refusal()

# how a route is declared, by what is wrong with its refusals
def refusing(trouble: Maybe<&2, String>) -> R.Declaration:
  match trouble:
    case None{}:
      R.Sound{}
    case Some{why}:
      R.RefusalsDeclaredWrong{why}

# what is wrong with these refusals beside those a route has already
def wrongly(
  refused: List<&2, Declared.Refusal()>,
  doc: D.Doc
) -> Maybe<&2, String>:
  match doc:
    case D.Doc{_, _, _, _, inputs, status, _, had, sends, _}:
      Declared.misrefused(List.append(&2, Declared.Refusal(), had, refused),
        status, inputs)

# what a route tells of and does, with these refusals after those it has
def telling(
  got: R.About & (R.Asked -> IO(R.Said)),
  refused: List<&2, Declared.Refusal()>
) -> R.About & (R.Asked -> IO(R.Said)):
  (about, run) = got
  match about:
    case R.About{id, says, inputs, status, answer, had, sends, tag}:
      (R.About{id, says, inputs, status, answer,
        List.append(&2, Declared.Refusal(), had, refused), sends, tag}, run)

# how a route is declared once it says these refusals too
def Refused(
  refused: List<&2, Declared.Refusal()>,
  route: Route()
) -> R.Declaration:
  match route:
    case R.Route{verb, path, more}:
      refusing(wrongly(refused, R.whole(verb, path, more(Unit{}))))
    case R.Group{_, _}:
      R.RefusalsDeclaredWrong{"a group takes no refusals: give them to its routes"}
    case R.Never{gone, _}:
      match gone:

# a route whose refusals of its own the document tells of, each a status and
# what is said of it:
# `T.refuses([(404, "No such note.")], T.get(..))`
def refuses(
  +refused: List<&2, Refusal()>,
  route: Route()
) -> R.Route<Refused(refused, route)>:
  match route:
    case R.Route{verb, path, more}:
      R.Route{verb, path, _u => telling(more(Unit{}), refused)}
    case R.Group{tag, routes}:
      R.Group{tag, routes}
    case R.Never{gone, _}:
      match gone:

# --- groups of routes ---

# these routes under one name in the document, its `tags`, by which Scalar and
# Swagger UI sort them: `T.tagged("Articles", [T.get(..), T.post(..)])`. Of one
# group inside another the inner name stands, so `tagged` around a joined list
# names those that have none. `""` names nothing
def tagged(tag: String, routes: List<&1, Route()>) -> List<&1, Route()>:
  [R.Group{tag, routes}]

# --- the headers of a route's answers ---

# a header a route says an answer of its has
def Sent() -> Data:
  Declared.Sent()

# how a route is declared, by what is wrong with its headers
def sending(trouble: Maybe<&2, String>) -> R.Declaration:
  match trouble:
    case None{}:
      R.Sound{}
    case Some{why}:
      R.HeadersDeclaredWrong{why}

# the headers a route has declared and these after them
def heading(
  got: R.About & (R.Asked -> IO(R.Said)),
  sends: List<&2, Declared.Sent()>
) -> R.About & (R.Asked -> IO(R.Said)):
  (about, run) = got
  match about:
    case R.About{id, says, inputs, status, answer, refused, had, tag}:
      (R.About{id, says, inputs, status, answer, refused,
        List.append(&2, Declared.Sent(), had, sends), tag}, run)

# what is wrong with these headers beside those a route has already
def misheaded(
  sends: List<&2, Declared.Sent()>,
  doc: D.Doc
) -> Maybe<&2, String>:
  match doc:
    case D.Doc{_, _, _, _, _, _, _, _, had, _}:
      Declared.missent(List.append(&2, Declared.Sent(), had, sends))

# how a route is declared once it says these headers too
def Declaring(
  sends: List<&2, Declared.Sent()>,
  route: Route()
) -> R.Declaration:
  match route:
    case R.Route{verb, path, more}:
      sending(misheaded(sends, R.whole(verb, path, more(Unit{}))))
    case R.Group{_, _}:
      R.HeadersDeclaredWrong{"a group takes no headers: give them to its routes"}
    case R.Never{gone, _}:
      match gone:

# a route whose answers' headers the document tells of, each a status, a name
# and what is said of it:
# `T.sends([(201, "Location", "Where the note is.")], T.post(..))`
def sends(
  +sends: List<&2, Sent()>,
  route: Route()
) -> R.Route<Declaring(sends, route)>:
  match route:
    case R.Route{verb, path, more}:
      R.Route{verb, path, _u => heading(more(Unit{}), sends)}
    case R.Group{tag, routes}:
      R.Group{tag, routes}
    case R.Never{gone, _}:
      match gone:

# what these routes, and the document of them at /openapi.json, answer to a
# request, whose body is the octets that arrived
def serve(
  title: String,
  version: String,
  routes: List<&1, Route()>,
  method: String,
  target: String,
  headers: List<&2, Http.Header>,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  R.serve(title, version, routes, method, target, headers, body)

# --- which route a request is for ---

# that a plugin, or the program, can ask which route a request is for, without
# serving it: give it methods and targets, as they are sent, and it gives for
# each, in their order, the id of the route that `serve` would ask.
# `Some{""}` is a route that has no id of its own, as two routes share it.
# None is a request that no route answers: a 404, a 405 or /openapi.json.
# thalia-auth opens routes by it. A request's line is a pair, `(method,
# target)`
def asked(
  routes: List<&1, Route()>
) -> List<&2, R.Line()> -> List<&2, Maybe<&2, String>>:
  requests => R.asked.each(R.told(routes, []), requests)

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
  routes: List<&1, Route()>,
  +method: String,
  +target: String,
  +headers: List<&2, Http.Header>,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  P.around(plugins, Http.Request{method, target, headers, ""},
    _u => R.serve(title, version, routes, method, target, headers, body))

# --- errors of an app's own shape ---

# the shape every error is answered in, and what makes a value of it. Its type
# says how it is declared, as a route's does
type Shaped<-declared: R.Declaration> is Type:
  Shaped{shape: S.Shape, told: @+status: U32 -> @+why: Why -> S.Of(shape)}

# what `serve_errors` takes: a shape that is declared right
def Errors() -> Type:
  Shaped<R.Sound{}>

# every error in this shape: `told` is given the status and why, and its value
# is what is sent. The shape is declared right as an answer's is
def errors(
  +shape: S.Shape,
  told: @+status: U32 -> @+why: Why -> S.Of(shape)
) -> Shaped<routed(Declared.trouble("/", Nil{}, shape))>:
  Shaped{shape, told}

# the text of a JSON string, "" for any other value
def text_of(value: Value.Json) -> String:
  Maybe.default(&2, String, Json.as_str(value), "")

# one part of the way to a place: a name, or a number as its digits
def part(value: Value.Json) -> Maybe<&2, String>:
  match value:
    case Value.JStr{name}:
      Some{name}
    case place:
      Some{Json.print(place)}

# the kind, place and text of one of thalia's errors
def problem_of(error: Value.Json) -> Maybe<&2, Problem>:
  +said = error
  Some{Problem{text_of(Json.get(said, "type")),
    Maybe.default(&2, List<&2, String>,
      Json.as_list(~String, ~part, Json.get(said, "loc")), Nil{}),
    text_of(Json.get(said, "msg"))}}

# a reason is the errors when it is a list, else one text
def why.of(found: Maybe<&2, List<&2, Problem>>, reason: Value.Json) -> Why:
  match found:
    case Some{problems}:
      Problems{problems}
    case None{}:
      Reason{text_of(reason)}

# a reason as data
def why(+reason: Value.Json) -> Why:
  why.of(Json.as_list(~Problem, ~problem_of, reason), reason)

# the body to send: the app's when it is of its shape, else thalia's
def fitted(got: R.Said, reason: Value.Json) -> Value.Json:
  match got:
    case R.Said{_, body}:
      body
    case _:
      R.detail(reason)

# a refusal in the app's shape, or as without one when its status or one of its
# headers can't be sent
def refusal(
  sends: Bool,
  +shape: S.Shape,
  told: @+status: U32 -> @+why: Why -> S.Of(shape),
  +headers: List<&2, Headers.Field()>,
  +status: U32,
  +reason: Value.Json
) -> Http.Reply:
  match sends:
    case True{}:
      R.reply(R.Headed{headers, status,
        fitted(answered(status, shape, told(status, why(reason))), reason)})
    case False{}:
      R.reply(R.Turned{headers, status, reason})

# an answer as it is sent, a refusal in the app's shape
def shown(
  +shape: S.Shape,
  told: @+status: U32 -> @+why: Why -> S.Of(shape),
  said: R.Said
) -> Http.Reply:
  match said:
    case R.Refused{+status, +reason}:
      refusal(Declared.is_status(status), shape, told, Nil{}, status, reason)
    case R.Turned{+headers, +status, +reason}:
      refusal(Bool.and(Declared.is_status(status), Headers.sound(headers)),
        shape, told, headers, status, reason)
    case other:
      R.reply(other)

# `serve_errors` of a request
def answering(
  errors: Errors(),
  plugins: List<&1, P.Plugin()>,
  title: String,
  version: String,
  routes: List<&1, Route()>,
  +method: String,
  +target: String,
  rest: List<&2, Http.Header> & Bytes.Bytes
) -> IO(Http.Reply):
  match errors:
    case Shaped{+shape, told}:
      (+headers, body) = rest
      P.around(plugins, Http.Request{method, target, headers, ""},
        _u => R.serve.by(said => shown(shape, told, said),
          docs => D.shaped(title, version, shape, docs), routes, method, target,
          headers, body))

# as `serve_with`, with every error in this shape: those of the routes, of a
# path or a method that has none, and of handlers, and in the document
def serve_errors(
  errors: Errors(),
  plugins: List<&1, P.Plugin()>,
  title: String,
  version: String,
  routes: List<&1, Route()>
) -> String -> String -> List<&2, Http.Header> -> Bytes.Bytes -> IO(Http.Reply):
  method => target => headers => body =>
    answering(errors, plugins, title, version, routes, method, target,
      (headers, body))
