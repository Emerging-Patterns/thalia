# A member of a body that no input is for is refused, and told by its name: a
# name typed wrong never passes as one that was left out. A route that has no
# input in its body doesn't look at it.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.57.0.0/src/http.bend as Http
import ezhttp@0.57.0.0/src/qs.bend as Qs
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ezjson@1.14.0.0/src/octets.bend as Octets
import 0xc5e55043351cdf0f8efa120da1a9b207/src/check.bend as Check
import ./defs/Bodies.bend as Defs
import ../src/unicode.bend as Unicode
import ../src/input.bend as I

# LAW: a member of another name is told, before those after it
law unknown_told:
  for +key: String
  for value: Value.Json
  for more: Value.Json
  for +known: List<&2, String>
  for +other: {List.contains(~String, ~String.eq, known, key) == False{} : Bool}
  {I.strays(Value.JPair{key, value, more}, known)
    == I.stray(key, value) <> I.strays(more, known) : List<&2, Value.Json>}

# LAW: when the inputs of a body were read, it has no member of another name
law none_unknown:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +len: U32
  for words: Array<U32>
  for +body: Value.Json
  for +values: I.Given(inputs)
  for +name: String
  for +names: List<&2, String>
  for +some: {I.names(I.Body{}, inputs) == name <> names : List<&2, String>}
  for +said: {Unicode.holds(Octets.octets(len, words)) == True{} : Bool}
  for +parsed: {Json.parse_octets(len, words) == Some{body} : Maybe<&2, Value.Json>}
  for +good: {I.given(inputs, path, query, headers, Bytes.Bytes{len, words})
    == Check.Good{values} : Check.Read<I.Given(inputs)>}
  {Defs.all_known(body, I.names(I.Body{}, inputs)) == True{} : Bool}
