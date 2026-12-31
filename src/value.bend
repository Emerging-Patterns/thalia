# Whether an `ezjson` value is one. Its type also has the cells that arrays and
# objects are made of, and a number may hold any text: printed as they are, these
# are no JSON. `any()` and `object()` take whatever a program has of that type,
# so it is judged here; every other shape's values are written as JSON by
# ezschema.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/shape.bend as S

# where a value stands: by itself, in the chain of an array's items, or in that
# of an object's members
type Part is Data:
  Whole{}
  Items{}
  Members{}

# whether this is what may stand there
def is_value(json: Value.Json, part: Part) -> Bool:
  match json part:
    case Value.JNull{} Whole{}:
      True{}
    case Value.JBool{_} Whole{}:
      True{}
    case Value.JStr{_} Whole{}:
      True{}
    case Value.JSpan{_, _} Whole{}:
      True{}
    case Value.JNum{raw} Whole{}:
      Value.num.ok(raw)
    case Value.JArr{items} Whole{}:
      is_value(items, Items{})
    case Value.JObj{members} Whole{}:
      is_value(members, Members{})
    case Value.JNil{} Items{}:
      True{}
    case Value.JCons{head, tail} Items{}:
      Bool.and(is_value(head, Whole{}), is_value(tail, Items{}))
    case Value.JNil{} Members{}:
      True{}
    case Value.JPair{_, value, more} Members{}:
      Bool.and(is_value(value, Whole{}), is_value(more, Members{}))
    case Value.JBind{_, _, value, more} Members{}:
      Bool.and(is_value(value, Whole{}), is_value(more, Members{}))
    case _ _:
      False{}

# `is_value` as a loop along a chain, after what was found so far: a list or
# an object may have any number of members
def is_value.loop(json: Value.Json, part: Part, so: Bool) -> Bool:
  match json part:
    case Value.JArr{items} Whole{}:
      is_value.loop(items, Items{}, so)
    case Value.JObj{members} Whole{}:
      is_value.loop(members, Members{}, so)
    case Value.JCons{head, tail} Items{}:
      is_value.loop(tail, Items{}, is_value.loop(head, Whole{}, so))
    case Value.JPair{_, value, more} Members{}:
      is_value.loop(more, Members{}, is_value.loop(value, Whole{}, so))
    case Value.JBind{_, _, value, more} Members{}:
      is_value.loop(more, Members{}, is_value.loop(value, Whole{}, so))
    case Value.JNum{raw} Whole{}:
      Bool.and(so, Value.num.ok(raw))
    case Value.JNull{} Whole{}:
      so
    case Value.JBool{_} Whole{}:
      so
    case Value.JStr{_} Whole{}:
      so
    case Value.JSpan{_, _} Whole{}:
      so
    case Value.JNil{} Items{}:
      so
    case Value.JNil{} Members{}:
      so
    case _ _:
      False{}

# whether a shape has an `any()` or an `object()` in it, however deep: only then
# can a value of its type be written as something that is no JSON
def loose(shape: S.Shape) -> Bool:
  match shape:
    case S.Any{}:
      True{}
    case S.Obj{}:
      True{}
    case S.Many{of}:
      loose(of)
    case S.Dict{of}:
      loose(of)
    case S.Opt{of}:
      loose(of)
    case S.Named{_, of}:
      loose(of)
    case S.Strict{of}:
      loose(of)
    case S.Row{_, _, _, of, rest}:
      Bool.or(loose(of), loose(rest))
    case _:
      False{}

# whether what was written of a shape is a JSON value. It is looked at only when
# the shape is loose
def fit(open: Bool, json: Value.Json) -> Bool:
  match open:
    case True{}:
      is_value.loop(json, Whole{}, True{})
    case False{}:
      True{}
