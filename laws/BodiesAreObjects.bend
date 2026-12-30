# A route with inputs in its body needs one that is a JSON object: without a
# body, with one that is no JSON and with one that is another value, that is what
# is told, and the inputs that are not in it are told of all the same. A route
# without such an input doesn't look at the body at all.
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import 0xfe1c5bb14c44218c9d4180a414d1e560/src/check.bend as Check
import ./defs/Errors.bend as Defs
import ../src/input.bend as I

# LAW: a body that no input is in isn't looked at
law not_looked_at:
  for +txt: String
  {I.body.for(Nil{}, txt) == Check.Good{Json.null()} : Check.Read<Value.Json>}

# LAW: one that isn't there is told
law no_body:
  for +name: String
  for +names: List<&2, String>
  {I.body.for(name <> names, "") == Check.Wrong{[Defs.error("missing",
    [Json.str("body")], "Field required", Json.null())]}
    : Check.Read<Value.Json>}

# LAW: one that is no JSON is
law no_json:
  for +name: String
  for +names: List<&2, String>
  for +first: Char
  for +rest: String
  for +parsed: {Json.parse(SCon{first, rest}) == None{}
    : Maybe<&2, Value.Json>}
  {I.body.for(name <> names, SCon{first, rest})
    == Check.Wrong{[Defs.error("json_invalid", [Json.str("body")],
      "JSON decode error", Json.obj([]))]} : Check.Read<Value.Json>}

# LAW: and one that is no object
law no_object:
  for +name: String
  for +names: List<&2, String>
  for +first: Char
  for +rest: String
  for +value: Value.Json
  for +parsed: {Json.parse(SCon{first, rest}) == Some{value}
    : Maybe<&2, Value.Json>}
  for +other: {Json.is_obj(value) == False{} : Bool}
  {I.body.for(name <> names, SCon{first, rest})
    == Check.Wrong{[Defs.error("model_attributes_type", [Json.str("body")],
      "Input should be a valid dictionary or object to extract fields from",
      value)]} : Check.Read<Value.Json>}

# LAW: an object is read
law object_read:
  for +name: String
  for +names: List<&2, String>
  for +first: Char
  for +rest: String
  for +members: Value.Json
  for +parsed: {Json.parse(SCon{first, rest}) == Some{Value.JObj{members}}
    : Maybe<&2, Value.Json>}
  {I.body.for(name <> names, SCon{first, rest})
    == Check.Good{Value.JObj{members}} : Check.Read<Value.Json>}
