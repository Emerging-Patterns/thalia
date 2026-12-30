# Schemas and errors, word for word.
import Base
import ezjson@1.13.0.0/main.bend as Json
import ezjson@1.13.0.0/src/value.bend as Value
import ../../src/number.bend as N

# a bound's digits, or `other` when there is none
def digits_or(bound: Maybe<&2, N.Int>, other: String) -> String:
  match bound:
    case None{}:
      other
    case Some{bound}:
      N.show(bound)

# the schema of a whole number, by the digits of its bounds
def whole(low: Maybe<&2, String>, high: Maybe<&2, String>) -> Value.Json:
  match low high:
    case None{} None{}:
      Json.obj([("type", Json.str("integer"))])
    case Some{low} None{}:
      Json.obj([("type", Json.str("integer")), ("minimum", Json.num(low))])
    case None{} Some{high}:
      Json.obj([("type", Json.str("integer")), ("maximum", Json.num(high))])
    case Some{low} Some{high}:
      Json.obj([("type", Json.str("integer")), ("minimum", Json.num(low)),
        ("maximum", Json.num(high))])

# one thing that is wrong, as pydantic tells it
def error(
  kind: String,
  way: List<&2, Value.Json>,
  says: String,
  input: Value.Json
) -> Value.Json:
  Json.obj([("type", Json.str(kind)),
    ("loc", Json.arr(List.reverse(&2, Value.Json, way))),
    ("msg", Json.str(says)), ("input", input)])

# one with something more to say of it
def error_with(
  kind: String,
  way: List<&2, Value.Json>,
  says: String,
  input: Value.Json,
  ctx: Value.Json
) -> Value.Json:
  Json.obj([("type", Json.str(kind)),
    ("loc", Json.arr(List.reverse(&2, Value.Json, way))),
    ("msg", Json.str(says)), ("input", input), ("ctx", ctx)])
