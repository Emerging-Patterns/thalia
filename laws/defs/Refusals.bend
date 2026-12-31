# What the laws of a route's refusals say of a route and of their shape.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../../main.bend as T
import ../../src/route.bend as R

# the type that says which of the two it is
def held(trouble: Maybe<&2, String>) -> Type:
  match trouble:
    case None{}:
      Empty
    case Some{_}:
      Unit

# some trouble is not none
def impossible(
  why: String,
  none: {Some{why} == None{} : Maybe<&2, String>}
) -> Empty:
  %none : held(_)
  Unit{}

# the shape of a refusal
def shape() -> Value.Json:
  Json.obj([("type", Json.str("object")),
    ("properties", Json.obj([("detail",
      Json.obj([("type", Json.str("string"))]))])),
    ("required", Json.arr([Json.str("detail")]))])
