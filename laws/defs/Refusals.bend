# What the laws of a route's refusals say of a route and of their shape.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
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

# the type of a route with refusals, by the trouble with them
def typed(trouble: Maybe<&2, String>) -> Type:
  match trouble:
    case None{}:
      R.Route
    case Some{why}:
      T.RefusalsDeclaredWrong<why>

# the route there is when there is no trouble with its refusals
def taken(
  trouble: Maybe<&2, String>,
  route: T.Refusing(trouble),
  none: {trouble == None{} : Maybe<&2, String>}
) -> R.Route:
  match trouble:
    case None{}:
      route
    case Some{why}:
      Empty.absurd(R.Route, impossible(why, none))

# the shape of a refusal
def shape() -> Value.Json:
  Json.obj([("type", Json.str("object")),
    ("properties", Json.obj([("detail",
      Json.obj([("type", Json.str("string"))]))])),
    ("required", Json.arr([Json.str("detail")]))])
