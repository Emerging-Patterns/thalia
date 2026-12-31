# Whether an `ezjson` value is one. Its type also has the cells that arrays and
# objects are made of, and a number may hold any text: printed as they are, these
# are no JSON. `any()` and `object()` take whatever a program has of that type,
# so it is judged here; every other shape's values are written as JSON by
# ezschema.
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import 0xb8685a1199becb25163d4313eaae360a/src/shape.bend as S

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

# --- values nested deep ---
#
# `is_value` uses the stack a member and a level of nesting, which a JavaScript
# build has little of. `is_value.down` is a loop along a chain and goes `deep`
# levels down, and what is nested further is looked at by `is_value.loop`, with
# its own stack of what is left to look at

# what is left to look at
type Left is Data:
  Left{json: Value.Json, part: Part}

# whether all that is left is what may stand there
def is_value.all(left: List<&2, Left>) -> Bool:
  match left:
    case Nil{}:
      True{}
    case Con{Left{json, part}, rest}:
      Bool.and(is_value(json, part), is_value.all(rest))

# `is_value.all` as a loop, after what was found so far. `fuel` is how many
# steps it may take, which no value in memory needs all of; past it the rest is
# found by `is_value.all`
def is_value.loop(fuel: Nat, left: List<&2, Left>, +so: Bool) -> Bool:
  match fuel left:
    case _ Nil{}:
      so
    case 0n left:
      Bool.and(so, is_value.all(left))
    case 1n+less Con{Left{Value.JArr{items}, Whole{}}, rest}:
      is_value.loop(less, Left{items, Items{}} <> rest, so)
    case 1n+less Con{Left{Value.JObj{members}, Whole{}}, rest}:
      is_value.loop(less, Left{members, Members{}} <> rest, so)
    case 1n+less Con{Left{Value.JCons{head, tail}, Items{}}, rest}:
      is_value.loop(less, Left{head, Whole{}} <> Left{tail, Items{}} <> rest, so)
    case 1n+less Con{Left{Value.JPair{_, value, more}, Members{}}, rest}:
      is_value.loop(less, Left{value, Whole{}} <> Left{more, Members{}} <> rest, so)
    case 1n+less Con{Left{Value.JBind{_, _, value, more}, Members{}}, rest}:
      is_value.loop(less, Left{value, Whole{}} <> Left{more, Members{}} <> rest, so)
    case 1n+less Con{Left{Value.JNum{raw}, Whole{}}, rest}:
      is_value.loop(less, rest, Bool.and(so, Value.num.ok(raw)))
    case 1n+less Con{Left{Value.JNull{}, Whole{}}, rest}:
      is_value.loop(less, rest, so)
    case 1n+less Con{Left{Value.JBool{_}, Whole{}}, rest}:
      is_value.loop(less, rest, so)
    case 1n+less Con{Left{Value.JStr{_}, Whole{}}, rest}:
      is_value.loop(less, rest, so)
    case 1n+less Con{Left{Value.JSpan{_, _}, Whole{}}, rest}:
      is_value.loop(less, rest, so)
    case 1n+less Con{Left{Value.JNil{}, Items{}}, rest}:
      is_value.loop(less, rest, so)
    case 1n+less Con{Left{Value.JNil{}, Members{}}, rest}:
      is_value.loop(less, rest, so)
    case _ _:
      False{}

# `is_value`, after what was found so far
def is_value.down(
  +fuel: Nat,
  +deep: Nat,
  json: Value.Json,
  part: Part,
  so: Bool
) -> Bool:
  match deep json part:
    case 0n Value.JArr{items} Whole{}:
      is_value.loop(fuel, [Left{items, Items{}}], so)
    case 0n Value.JObj{members} Whole{}:
      is_value.loop(fuel, [Left{members, Members{}}], so)
    case 1n+less Value.JArr{items} Whole{}:
      is_value.down(fuel, less, items, Items{}, so)
    case 1n+less Value.JObj{members} Whole{}:
      is_value.down(fuel, less, members, Members{}, so)
    case deep Value.JCons{head, tail} Items{}:
      is_value.down(fuel, deep, tail, Items{}, is_value.down(fuel, deep, head, Whole{}, so))
    case deep Value.JPair{_, value, more} Members{}:
      is_value.down(fuel, deep, more, Members{}, is_value.down(fuel, deep, value, Whole{}, so))
    case deep Value.JBind{_, _, value, more} Members{}:
      is_value.down(fuel, deep, more, Members{}, is_value.down(fuel, deep, value, Whole{}, so))
    case _ Value.JNum{raw} Whole{}:
      Bool.and(so, Value.num.ok(raw))
    case _ Value.JNull{} Whole{}:
      so
    case _ Value.JBool{_} Whole{}:
      so
    case _ Value.JStr{_} Whole{}:
      so
    case _ Value.JSpan{_, _} Whole{}:
      so
    case _ Value.JNil{} Items{}:
      so
    case _ Value.JNil{} Members{}:
      so
    case _ _ _:
      False{}

# the steps the loop may take, more than any value in memory needs. It is said
# by the value, so that a proof about any value does not count them out
def is_value.fuel(json: Value.Json) -> Nat:
  match json:
    case Value.JNil{}:
      0n
    case _:
      4294967295n

# whether a value is one, on a stack that does not grow with it past 1,000
# levels
def is_value.deep(+json: Value.Json) -> Bool:
  is_value.down(is_value.fuel(json), 1000n, json, Whole{}, True{})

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
      is_value.deep(json)
    case False{}:
      True{}
