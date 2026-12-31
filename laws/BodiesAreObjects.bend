# A route with inputs in its body needs one that is a JSON object: without a
# body, with one that is no JSON and with one that is another value, that is what
# is told, and the inputs that are not in it are told of all the same. A route
# without such an input doesn't look at the body at all. A body is its octets:
# `len` of them, packed in `words`. What they are as JSON is what their text is
# (ezjson's laws/OctetsReadAsText.bend).
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ezjson@1.14.0.0/src/octets.bend as Octets
import 0x4cb0e0d8185444cac9db14c5c6183289/src/check.bend as Check
import ./defs/Errors.bend as Defs
import ../src/unicode.bend as Unicode
import ../src/input.bend as I

# LAW: a body that no input is in isn't looked at
law not_looked_at:
  for octets: Bytes.Bytes
  {I.body.for(Nil{}, octets) == Check.Good{Json.null()} : Check.Read<Value.Json>}

# LAW: one that isn't there is told
law no_body:
  for +name: String
  for +names: List<&2, String>
  for words: Array<U32>
  {I.body.for(name <> names, Bytes.Bytes{0, words}) == Check.Wrong{[Defs.error("missing",
    [Json.str("body")], "Field required", Json.null())]}
    : Check.Read<Value.Json>}

# LAW: one that is no JSON is
law no_json:
  for +name: String
  for +names: List<&2, String>
  for +len: U32
  for words: Array<U32>
  for +some: {U32.is_zero(len) == False{} : Bool}
  for +parsed: {Json.parse_octets(len, words) == None{}
    : Maybe<&2, Value.Json>}
  {I.body.for(name <> names, Bytes.Bytes{len, words})
    == Check.Wrong{[Defs.error("json_invalid", [Json.str("body")],
      "JSON decode error", Json.obj([]))]} : Check.Read<Value.Json>}

# LAW: and one that is no object
law no_object:
  for +name: String
  for +names: List<&2, String>
  for +len: U32
  for words: Array<U32>
  for +some: {U32.is_zero(len) == False{} : Bool}
  for +value: Value.Json
  for +said: {Unicode.holds(Octets.octets(len, words)) == True{} : Bool}
  for +parsed: {Json.parse_octets(len, words) == Some{value}
    : Maybe<&2, Value.Json>}
  for +other: {Json.is_obj(value) == False{} : Bool}
  {I.body.for(name <> names, Bytes.Bytes{len, words})
    == Check.Wrong{[Defs.error("model_attributes_type", [Json.str("body")],
      "Input should be a valid dictionary or object to extract fields from",
      value)]} : Check.Read<Value.Json>}

# LAW: an object is read
law object_read:
  for +name: String
  for +names: List<&2, String>
  for +len: U32
  for words: Array<U32>
  for +some: {U32.is_zero(len) == False{} : Bool}
  for +members: Value.Json
  for +said: {Unicode.holds(Octets.octets(len, words)) == True{} : Bool}
  for +parsed: {Json.parse_octets(len, words) == Some{Value.JObj{members}}
    : Maybe<&2, Value.Json>}
  {I.body.for(name <> names, Bytes.Bytes{len, words})
    == Check.Good{Value.JObj{members}} : Check.Read<Value.Json>}
