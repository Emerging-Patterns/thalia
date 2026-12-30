# A JSON body that has the name of a body input twice is refused: the second
# member of the name is told, at the way to it, with its value, beside all else
# that is wrong. So the handler doesn't run, and no other reading of the body,
# such as the last value that a proxy takes, is ever served. A name that no
# input has is no one's to read: it is treated as other such members are. That
# holds for the body itself here; for the records in it, ezschema's
# laws/RepeatedNamesAreRefused.bend. What a handler takes as raw JSON is handed
# on as it came. A query and a header keep their own rule: the last value, or a
# list of all.
#
# also rests on: laws/HandlersGetOnlyWhatFits.bend, `wrong_stops`
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.50.0.0/src/http.bend as Http
import ezhttp@0.50.0.0/src/qs.bend as Qs
import ezjson@1.14.0.0/src/value.bend as Value
import 0x722da0b4f85a11a943a2858c26a6fa93/src/check.bend as Check
import 0x722da0b4f85a11a943a2858c26a6fa93/src/declared.bend as Declared
import ../src/input.bend as I

# LAW: what is wrong with a body ends with the names it has twice
law repeats_told:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Value.Json
  for +known: List<&2, String>
  Sigma<&2, &2, List<&2, Value.Json>, before =>
    {Check.errors.of(I.Given(inputs), I.take(inputs, path, query, headers,
        Check.Good{body}, known))
      == List.append(&2, Value.Json, before, I.doubled(body, known))
      : List<&2, Value.Json>}>

# LAW: among those told is each of the names there are
law each_told:
  for +body: Value.Json
  for +known: List<&2, String>
  for +name: String
  for +one: {Declared.has(name, known) == True{} : Bool}
  for +good: {I.doubled(body, known) == Nil{} : List<&2, Value.Json>}
  {Check.repeated([Value.JStr{name}, Value.JStr{"body"}], body, name) == Nil{}
    : List<&2, Value.Json>}

# LAW: so the inputs of a body that has one are not read
law none_read:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for octets: Bytes.Bytes
  for +body: Value.Json
  for +values: I.Given(inputs)
  for +parsed: {I.body.for(I.names(I.Body{}, inputs), octets)
    == Check.Good{body} : Check.Read<Value.Json>}
  for +good: {I.given(inputs, path, query, headers, octets)
    == Check.Good{values} : Check.Read<I.Given(inputs)>}
  {I.doubled(body, I.names(I.Body{}, inputs)) == Nil{}
    : List<&2, Value.Json>}

# LAW: and one that has none is read as its members say, with those told that no
# input is for
law once_as_before:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Value.Json
  for +known: List<&2, String>
  for +once: {I.doubled(body, known) == Nil{} : List<&2, Value.Json>}
  {I.take(inputs, path, query, headers, Check.Good{body}, known)
    == I.before(I.Given(inputs), I.gather(inputs,
      I.Asked{path, query, headers, Some{body}}), I.strays(body, known))
    : Check.Read<I.Given(inputs)>}
