# thalia

JSON APIs over HTTP for [Bend 2](https://github.com/bendlang/bend). You declare
a route once: what it is given, what it answers, and what both mean. From that
come the types of its handler, the checks of every request, the answer's JSON
and the OpenAPI document at `/openapi.json`.

If you know Elysia or FastAPI you know the idea. What is different: a mistake in
a declaration is an error of the compiler, and what thalia promises about
requests is proven, not tested.

It has no server of its own: [ezhttp](https://github.com/Emerging-Patterns/ezhttp)
takes the requests.

## A route

```
import ./thalia/main.bend as T

# what is answered
def model() -> T.Shape():
  T.named("Model", T.record([
    T.field("id", T.whole()),
    T.field("state", T.one_of(["draft", "printed"])),
    T.needed("grams", "before slicing", T.nullable(T.decimal()))]))

# the handler: a function of the route's inputs
def show(+id: U32, +full: Bool) -> IO(T.Reply<T.Of(model())>):
  IO.pure(T.Reply<T.Of(model())>, T.Ok{T.make(model())(
    "id", id, "state", "draft", "grams", None{})})

def routes() -> List<&1, T.Route()>:
  [T.get("/models/{id}", "get_model", "A model by its number.",
    [T.path(T.field("id", T.whole())),
      T.query(T.or("full", "with its parts", T.flag(), False{}))],
    model(), show)]

# one request: T.serve("models", "1.0", routes(), method, target, body)
```

```
GET /models/7            200  {"id":7,"state":"draft","grams":null}
GET /models/x            422  {"detail":[{"type":"int_parsing","loc":["path","id"],"msg":"Input should be a valid integer, unable to parse string as an integer","input":"x"}]}
DELETE /models/7         405  {"detail":"Method Not Allowed"}
GET /openapi.json        200  the document
```

Errors have the form FastAPI's have. A whole program with a server around it is
[examples/rooms/main.bend](examples/rooms/main.bend):

```
bend examples/rooms/main.bend -o rooms
./rooms 8000
```

## Beside FastAPI and Elysia

| | FastAPI | Elysia | thalia |
| :-- | :-- | :-- | :-- |
| A record | `class Model(BaseModel)` | `t.Object({...})` | `T.record([...])` |
| Its type | `Model` | `typeof model.static` | `T.Of(model())` |
| An input | a parameter, `Query()`, `Body()` | `params`, `query`, `body` | `T.path`, `T.query`, `T.body` |
| Optional | `x: int \| None = None` | `t.Optional(t.Number())` | `T.optional("x", "", T.whole())` |
| A default | `x: int = 10` | `t.Number({ default: 10 })` | `T.or("x", "", T.whole(), 10)` |
| Bounds | `Query(ge=1, le=50)` | `t.Integer({ minimum: 1, maximum: 50 })` | `T.between(1, 50)` |
| One of some names | `Literal["a", "b"]` | `t.UnionEnum(["a", "b"])` | `T.one_of(["a", "b"])` |
| Refuse | `raise HTTPException(404, "...")` | `status(404, "...")` | `T.No{404, "..."}` |

## What a value may be

| Shape | A handler gets |
| :-- | :-- |
| `text()`, `one_of(names)` | `String` |
| `whole()`, `between(1, 50)` | `U32`, 0 to 4294967295 |
| `integer()`, `integer.between(T.minus(20), T.plus(60))` | `T.Int()`, as far below 0 as above |
| `decimal()` | `T.Decimal()`: its digits as they were sent, `12.40` too |
| `flag()` | `Bool` |
| `list(shape)` | `List<&2, T.Of(shape)>` |
| `nullable(shape)` | `Maybe<&2, T.Of(shape)>` |
| `record(fields)`, `named(name, shape)` | `T.Of(shape)`, made with `T.make` |
| `object()`, `any()` | ezjson's `Json` |

A field is `field(name, shape)`, or `needed(name, says, shape)` with a text for
the document, `optional(name, says, shape)`, a `Maybe`, or
`or(name, says, shape, value)` with the value that stands in for a missing one.

## What doesn't compile

A record is filled by its fields' names. Two that are swapped, one left out or
one typed wrong are errors:

```
T.make(seed())("id", 1, "from", "Peru", "name", "Bean")
- expected : a function type
- observed : TheNextFieldIs<"name", "from">
```

So is a route whose path and inputs don't agree, and a handler of other types
than its route's:

```
T.get("/seeds/{no}", "get_seed", "", [T.path(T.field("id", T.whole()))], T.text(), show)
- expected : RouteDeclaredWrong<"a {name} in the path has no path input">
```

## A handler of several steps

`then` hands a step's value to the next one, or stops at a refusal; `reading`
does so with a last step that needs no IO.

```
T.then(User, Model, signed_in(token), user => find(user, id))
```

## What it guarantees

Each line is a file under `laws/`, said for every shape, every list of routes
and every request, and proven by the file of the same name under `proofs/`.
`bend PROOF.bend` checks all of them.

| | Law |
| :-- | :-- |
| **What a handler gets** | |
| It runs only when every input fits, on exactly the values that were sent | [HandlersGetOnlyWhatFits](laws/HandlersGetOnlyWhatFits.bend) |
| Bounds, names and numbers hold for each of them | [ReadValuesFit](laws/ReadValuesFit.bend) |
| Each comes from its own name in its own place | [InputsComeFromTheirPlace](laws/InputsComeFromTheirPlace.bend) |
| A missing optional is `None`, a missing default the default | [MissingInputs](laws/MissingInputs.bend) |
| A text in a path or a query is read as the number it says | [TextsAreReadAsNumbers](laws/TextsAreReadAsNumbers.bend) |
| Whole numbers go below 0 and never run over | [NumbersBelowZero](laws/NumbersBelowZero.bend) |
| **What a client is told** | |
| Everything that is wrong, and nothing when all fits | [WrongValuesAreTold](laws/WrongValuesAreTold.bend) |
| In pydantic's words | [ErrorsSayWhatIsWrong](laws/ErrorsSayWhatIsWrong.bend) |
| A body that is missing, no JSON or no object | [BodiesAreObjects](laws/BodiesAreObjects.bend) |
| A member of the body that no input is for | [UnknownMembersRefused](laws/UnknownMembersRefused.bend) |
| **What is answered** | |
| What is written and read again is the same value | [WrittenValuesReadBack](laws/WrittenValuesReadBack.bend) |
| The JSON of each shape, word for word | [ValuesAreWrittenAsJson](laws/ValuesAreWrittenAsJson.bend) |
| An answer that doesn't fit its shape is not sent, but 500 | [AnswersFitTheirShape](laws/AnswersFitTheirShape.bend) |
| A handler stops at the first step that refuses | [StepsStopAtARefusal](laws/StepsStopAtARefusal.bend) |
| **Which route answers** | |
| The first with the path and the method; 405 exactly when the path is known under another method only, else 404 | [FirstRouteAnswers](laws/FirstRouteAnswers.bend) |
| Paths match part by part, decoded after they are split | [PathsMatchPartByPart](laws/PathsMatchPartByPart.bend) |
| An input in the path is always there and never empty | [PathInputsAreGiven](laws/PathInputsAreGiven.bend) |
| HEAD is answered as GET | [HeadIsAnsweredAsGet](laws/HeadIsAnsweredAsGet.bend) |
| **What compiles** | |
| A record has each value in the field it was named for | [RecordsFilledByName](laws/RecordsFilledByName.bend) |
| A route's path, names and handler agree | [WrongRoutesDoNotCompile](laws/WrongRoutesDoNotCompile.bend) |
| **The document** | |
| It holds the routes there are and no others | [DocumentHoldsTheRoutes](laws/DocumentHoldsTheRoutes.bend) |
| It has exactly a route's inputs, and says `required` of exactly those that are | [DocumentTellsTheInputs](laws/DocumentTellsTheInputs.bend) |
| It has the status and the schema of every answer | [DocumentTellsTheAnswers](laws/DocumentTellsTheAnswers.bend) |
| The schema of each shape, word for word | [SchemasSayTheShapes](laws/SchemasSayTheShapes.bend) |

Not proven, and why:

- That a JSON schema takes exactly the values that are read. Bend has no meaning
  of JSON Schema to hold it against; the schemas are fixed word for word instead.
- A null inside an optional or a nullable reads as none, as JSON has one null.
- Parsing and printing JSON is ezjson's, connections are ezhttp's. The flake's
  `smoke` check runs the example over a real connection.

## Limits

- A handler takes its inputs in the order they are declared. Two texts beside
  each other can be swapped there and still compile: Bend has no names for
  arguments to check.
- `one_of` gives a `String`. Its names are checked in every request and in every
  answer, not by the compiler.
- Two different shapes with one name: the document has the first.
- A handler's own refusals, such as its 404, are not in the document.
- An input in the query is a single value or a list of them. A body is a JSON
  object. There are no headers, cookies, forms or streams.

## Install

thalia is not on [the hub](https://hub.bend-lang.com) yet. Until it is, take the
folder: `import ./thalia/main.bend as T`. It is built and checked on the Bend that
[flake.nix](flake.nix) pins, with the ezhttp and ezjson that [ez.toml](ez.toml)
names; use the same ones, so that the types agree.

```
nix develop
bend PROOF.bend      # every guarantee
bolt check           # style, and a law for every def
nix flake check      # both, the example on loopback, what must not compile
```
