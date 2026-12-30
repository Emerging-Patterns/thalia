# thalia: HTTP APIs in JSON, declared once. A route says what it is given, what
# it answers and what both mean. From that come the arguments its handler
# takes, the checks of a request, the answer's JSON and the OpenAPI document at
# /openapi.json.
#
#   def model() -> T.Shape():
#     T.named("Model", T.record([
#       T.field("id", T.text()),
#       T.needed("grams", "before slicing", T.nullable(T.decimal()))]))
#
#   def routes() -> List<&1, T.Route()>:
#     [T.get("/models/{id}", "get_model", "A model by its id.",
#       [T.path(T.field("id", T.text())),
#         T.query(T.or("limit", "", T.between(1, 50), 10))],
#       model(), +id => +limit => ...)]    # IO(T.Reply<T.Of(model())>)
#
#   T.serve("models", "1.0", routes(), method, target, body)
#
# A request that doesn't fit never gets to its handler, and a handler that
# doesn't fit its route doesn't compile. This file is the whole public
# interface; everything under src/ is internal.
import Base
import ezhttp@0.36.0.0/src/http.bend as Http
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ./src/number.bend as N
import ./src/shape.bend as S
import ./src/check.bend as Check
import ./src/input.bend as I
import ./src/declared.bend as Declared
import ./src/document.bend as D
import ./src/route.bend as R

# --- what a value may be ---

# what a value may be
def Shape() -> Data:  # noqa: L001 re-export of the type S.Shape
  S.Shape

# the type of a shape's values: `T.Of(model())`
def Of(shape: S.Shape) -> Data:  # noqa: L001 re-export of S.Of
  S.Of(shape)

# a text
def text() -> S.Shape:  # noqa: L001 the S.Str constructor
  S.Str{}

# one of these texts
def one_of(names: List<&2, String>) -> S.Shape:  # noqa: L001 the S.One constructor
  S.One{names}

# a whole number, 0 to 4294967295
def whole() -> S.Shape:  # noqa: L001 the S.Whole constructor
  S.Whole{0, None{}}

# a whole number from `low` to `high`
def between(low: U32, high: U32) -> S.Shape:  # noqa: L001 the S.Whole constructor
  S.Whole{low, Some{high}}

# a whole number below 0 too: 4294967295 at most either side
def integer() -> S.Shape:  # noqa: L001 the S.Signed constructor
  S.Signed{None{}, None{}}

# a whole number from `low` to `high`: `T.integer.between(T.minus(20), T.plus(60))`
def integer.between(low: N.Int, high: N.Int) -> S.Shape:
  S.Signed{Some{low}, Some{high}}

# a number, by its decimal digits
def decimal() -> S.Shape:  # noqa: L001 the S.Dec constructor
  S.Dec{}

# true or false
def flag() -> S.Shape:  # noqa: L001 the S.Flag constructor
  S.Flag{}

# a list of these
def list(of: S.Shape) -> S.Shape:  # noqa: L001 the S.Many constructor
  S.Many{of}

# one of these, or null
def nullable(of: S.Shape) -> S.Shape:  # noqa: L001 the S.Opt constructor
  S.Opt{of}

# a shape the document describes once, by name
def named(name: String, of: S.Shape) -> S.Shape:  # noqa: L001 the S.Named constructor
  S.Named{name, of}

# an object of any members
def object() -> S.Shape:  # noqa: L001 the S.Obj constructor
  S.Obj{}

# any value at all
def any() -> S.Shape:  # noqa: L001 the S.Any constructor
  S.Any{}

# an object with these fields
def record(fields: List<&2, S.Field>) -> S.Shape:  # noqa: L001 re-export of S.record
  S.record(fields)

# --- fields ---

# a field of a record, or an input
def Field() -> Data:  # noqa: L001 re-export of the type S.Field
  S.Field

# a field that has to be there; `says` is what the document has of it
def needed(name: String, says: String, shape: S.Shape) -> S.Field:  # noqa: L001 the S.Field constructor
  S.Field{name, says, S.Needed{}, shape}

# a field whose name says it all
def field(name: String, shape: S.Shape) -> S.Field:  # noqa: L001 the S.Field constructor
  S.Field{name, "", S.Needed{}, shape}

# a field that may be missing or null, a Maybe
def optional(name: String, says: String, shape: S.Shape) -> S.Field:  # noqa: L001 the S.Field constructor
  S.Field{name, says, S.Optional{}, shape}

# a field that `value` stands in for when it is missing
def or(  # noqa: L001 the S.Field constructor
  name: String,
  says: String,
  +shape: S.Shape,
  value: S.Of(shape)
) -> S.Field:
  S.Field{name, says, S.Or{S.json(shape, value)}, shape}

# --- values ---

# the value of a record, each field after its name and in the order they are
# declared: `T.make(model())("id", "7", "grams", None{})`. Another name, one too
# many or too few, or a value of another type doesn't compile
def make(+shape: S.Shape) -> S.Makes(shape, S.Of(shape)):  # noqa: L001 re-export of S.make
  S.make(shape)

# a value as JSON
def json(+shape: S.Shape, value: S.Of(shape)) -> Value.Json:  # noqa: L001 re-export of S.json
  S.json(shape, value)

# a number by its decimal digits
def Decimal() -> Data:  # noqa: L001 re-export of the type S.Decimal
  S.Decimal

# the number with these digits: `T.digits("12.40")`
def digits(txt: String) -> S.Decimal:  # noqa: L001 the S.Decimal constructor
  S.Decimal{txt}

# a number's digits
def digits.of(number: S.Decimal) -> String:
  S.Decimal{txt} = number
  txt

# a whole number that may be below 0
def Int() -> Data:  # noqa: L001 re-export of the type N.Int
  N.Int

# this far above 0
def plus(size: U32) -> N.Int:
  N.Plus{size}

# this far below 0
def minus(size: U32) -> N.Int:
  N.minus(size)

# how far a whole number is from 0
def size(number: N.Int) -> U32:
  match number:
    case N.Plus{size}:
      size
    case N.Minus{size}:
      size

# whether a whole number is below 0
def is_below(number: N.Int) -> Bool:
  match number:
    case N.Plus{_}:
      False{}
    case N.Minus{_}:
      True{}

# whether the first whole number is less than the second
def is_less(one: N.Int, two: N.Int) -> Bool:  # noqa: L001 re-export of N.less
  N.less(one, two)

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

# a member of the JSON object the request has for a body
def body(field: S.Field) -> I.Input:  # noqa: L001 the I.Input constructor
  I.Input{I.Body{}, field}

# --- answers ---

# a handler's answer, or the status and the reason there is none
type Reply<-A: Data> is Data:
  Ok{value: A}
  No{status: U32, why: String}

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

# a handler's answer in JSON, held against its shape
def said(+status: U32, +answer: S.Shape, reply: Reply<S.Of(answer)>) -> R.Said:
  match reply:
    case Ok{value}:
      +sends = S.json(answer, value)
      sent(List<&2, S.Of(answer)>, status, sends,
        Check.read(answer, [Check.At{[Json.str("response")], sends}]))
    case No{status, why}:
      R.Said{status, R.detail(Json.str(why))}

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

# what a route does with a request
def on(
  +inputs: List<&2, I.Input>,
  +status: U32,
  +answer: S.Shape,
  handler: I.Takes(inputs, IO(Reply<S.Of(answer)>)),
  asked: R.Asked
) -> IO(R.Said):
  R.Asked{path, query, body} = asked
  run(inputs, status, answer, handler, I.given(inputs, path, query, body))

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

# a route. `id` is its name for programs, `says` is what the document has for
# people and for models that choose a tool, and `status` is that of an answer
def route(
  verb: String,
  +path: String,
  id: String,
  says: String,
  +inputs: List<&2, I.Input>,
  +status: U32,
  +answer: S.Shape,
  handler: Handler(Declared.trouble(path, inputs, answer), inputs, answer)
) -> R.Route:
  R.Route{D.Doc{verb, path, id, says, inputs, status, answer},
    does(Declared.trouble(path, inputs, answer), inputs, status, answer,
      handler)}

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

# what these routes, and the document of them at /openapi.json, answer to a
# request
def serve(  # noqa: L001 re-export of R.serve
  title: String,
  version: String,
  routes: List<&1, R.Route>,
  method: String,
  target: String,
  body: String
) -> IO(Http.Reply):
  R.serve(title, version, routes, method, target, body)
