# thalia reference

## Beside FastAPI and Elysia

| | FastAPI | Elysia | thalia |
| :--- | :--- | :--- | :--- |
| A record | `class Model(BaseModel)` | `t.Object({...})` | `T.record([...])` |
| Its type | `Model` | `typeof model.static` | `T.Of(model())` |
| An input | parameter, `Query()`, `Body()` | `params`, `query`, `body` | `T.path`, `T.query`, `T.body` |
| Optional | `x: int \| None = None` | `t.Optional(t.Number())` | `T.optional("x", "", T.whole())` |
| Default | `x: int = 10` | `t.Number({ default: 10 })` | `T.or("x", "", T.whole(), 10)` |
| Bounds | `Query(ge=1, le=50)` | `t.Integer({ minimum: 1, maximum: 50 })` | `T.between(1, 50)` |
| Enum | `Literal["a", "b"]` | `t.UnionEnum(["a", "b"])` | `T.one_of(["a", "b"])` |
| Refuse | `raise HTTPException(404, "...")` | `status(404, "...")` | `T.No{404, "..."}` |

## Shapes and fields

| Shape | Handler type |
| :--- | :--- |
| `text()`, `one_of(names)` | `String` |
| `whole()`, `between(1, 50)` | `U32` (`0` to `4294967295`) |
| `integer()`, `integer.between(T.minus(20), T.plus(60))` | `T.Int()` (unbounded signed integer) |
| `decimal()` | `T.Decimal()` (exact decimal digits preserved) |
| `flag()` | `Bool` |
| `list(shape)` | `List<&2, T.Of(shape)>` |
| `nullable(shape)` | `Maybe<&2, T.Of(shape)>` |
| `record(fields)`, `named(name, shape)` | `T.Of(shape)` (constructed with `T.make`) |
| `object()`, `any()` | `ezjson` `Json` |

Field constructors: `field(name, shape)`, `needed(name, description, shape)`, `optional(name, description, shape)` (`Maybe`), and `or(name, description, shape, default)`.

## Compile-time checks

Records are constructed by field name with `T.make`: swapped, missing, or mistyped fields fail to compile (`TheNextFieldIs<expected, got>`). Route declarations whose path placeholders and `T.path(...)` inputs disagree, or whose handler signature does not match its inputs/output, fail to compile (`RouteDeclaredWrong<...>`).

## Multi-step handlers

Compose fallible steps with `T.then` (short-circuiting on `T.No{status, detail}`) and `T.reading` (for a final pure step):

```bend
T.then(User, Model, signed_in(token), user => find(user, id))
```

## Full server example

`examples/rooms/main.bend` wires `thalia` into `ezhttp`:

```bash
bend examples/rooms/main.bend -o rooms
./rooms 8000
```

Match the `ezhttp` and `ezjson` versions in `ez.toml` so shared types align.

## Guarantees and limits

Proved guarantees live in [LAWS.bend](../LAWS.bend) / [laws/](../laws/) / [proofs/](../proofs/) (`bend PROOF.bend` prints `ALL PROOFS CHECK`).

Current limits:
- Handlers receive inputs positionally in declaration order.
- `one_of` values have type `String` and are validated at runtime on requests and responses.
- If two distinct shapes share a `named` name, `/openapi.json` keeps the first.
- Handler refusals (`T.No{...}`) are not emitted in `/openapi.json`.
- Query inputs support single values or lists; request bodies are JSON objects (no headers, cookies, forms, or streams yet).
- JSON Schema equivalence is fixed word-for-word rather than proved against a formal JSON Schema semantics; `null` inside an optional/nullable field decodes as `None`.
