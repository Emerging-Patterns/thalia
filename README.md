# thalia

Typed JSON APIs over HTTP for [Bend 2](https://github.com/bendlang/bend). Declare a route once to get typed handlers, request validation, JSON serialization, and an OpenAPI document at `/openapi.json` (served over [ezhttp](https://github.com/Emerging-Patterns/ezhttp)).

See [docs/reference.md](docs/reference.md) for shapes, FastAPI/Elysia comparisons, and compile-time checks.

## Install

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run):

<!-- x-release-please-start-version -->
```bend
import thalia@0.0.0.0/main.bend as T
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/thalia@0.0.0.0>.
<!-- x-release-please-end -->

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/thalia
```

## Usage

<!-- x-release-please-start-version -->
```bend
import thalia@0.0.0.0/main.bend as T
# x-release-please-end

def model() -> T.Shape():
  T.named("Model", T.record([
    T.field("id", T.whole()),
    T.field("state", T.one_of(["draft", "printed"])),
    T.needed("grams", "before slicing", T.nullable(T.decimal()))]))

def show(+id: U32, +full: Bool) -> IO(T.Reply<T.Of(model())>):
  IO.pure(T.Reply<T.Of(model())>, T.Ok{T.make(model())(
    "id", id, "state", "draft", "grams", None{})})

def routes() -> List<&1, T.Route()>:
  [T.get("/models/{id}", "get_model", "A model by its number.",
    [T.path(T.field("id", T.whole())),
      T.query(T.or("full", "with its parts", T.flag(), False{}))],
    model(), show)]
```

Serve requests with `T.serve("models", "1.0", routes(), method, target, body)`; see `examples/rooms/main.bend` for a full `ezhttp` server.
