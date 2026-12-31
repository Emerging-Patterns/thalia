# What is wrong is told as pydantic tells it: a list of all of it, each with its
# `type`, the way to it as `loc`, what it says to people as `msg`, and the `input`
# there was.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./defs/Schemas.bend as Defs
import ../src/check.bend as Check

# LAW: one that is missing
law missing_said:
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  {Check.missing(way, input)
    == Defs.error("missing", way, "Field required", input) : Value.Json}

# LAW: a text that is no JSON
law no_json_said:
  for +way: List<&2, Value.Json>
  {Check.no_json(way) == Defs.error("json_invalid", way, "JSON decode error",
    Value.JObj{Value.JNil{}}) : Value.Json}

# LAW: a value of another kind says what it should be
law kind_said:
  for -A: Data
  for +kind: String
  for +says: String
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  {Check.refuse(A, kind, says, Check.At{way, input})
    == Check.Wrong{[Defs.error(kind, way, "Input should be " ++ says, input)]}
    : Check.Read<A>}

# LAW: a number below its bound says the bound
law low_said:
  for -A: Data
  for +bound: String
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  {Check.low(A, bound, Check.At{way, input})
    == Check.Wrong{[Defs.error_with("greater_than_equal", way,
      "Input should be greater than or equal to " ++ bound, input,
      Json.obj([("ge", Json.num(bound))]))]} : Check.Read<A>}

# LAW: so does one above it
law high_said:
  for -A: Data
  for +bound: String
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  {Check.high(A, bound, Check.At{way, input})
    == Check.Wrong{[Defs.error_with("less_than_equal", way,
      "Input should be less than or equal to " ++ bound, input,
      Json.obj([("le", Json.num(bound))]))]} : Check.Read<A>}

# LAW: a text that is none of the names says them
law names_said:
  for +names: List<&2, String>
  for +txt: String
  for +way: List<&2, Value.Json>
  for +other: {List.contains(~String, ~String.eq, names, txt) == False{} : Bool}
  {Check.one(names, Check.At{way, Json.str(txt)})
    == Check.Wrong{[Defs.error_with("enum", way,
      "Input should be " ++ Check.listed(names), Json.str(txt),
      Json.obj([("expected", Json.str(Check.listed(names)))]))]}
    : Check.Read<String>}

# LAW: a name that is there twice is told of with its second value
law twice_said:
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  {Check.twice(way, Some{value}) == [Defs.error("duplicate_forbidden", way,
    "Duplicate inputs are not permitted", value)] : List<&2, Value.Json>}
