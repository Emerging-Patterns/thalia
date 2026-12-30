# proofs of laws/BodiesAreObjects.bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezjson@1.13.0.0/main.bend as Json
import ezjson@1.13.0.0/src/value.bend as Value
import 0x84a347f33b0252d59c1241bc8bb63664/src/check.bend as Check
import ../laws/BodiesAreObjects.bend as Laws
import ../src/input.bend as I

# a body that has octets is read as what they are parsed as
law body_parsed:
  for +len: U32
  for words: Array<U32>
  for +got: Maybe<&2, Value.Json>
  for +some: {U32.is_zero(len) == False{} : Bool}
  for +parsed: {Json.parse_octets(len, words) == got : Maybe<&2, Value.Json>}
  {I.body.read(Bytes.Bytes{len, words})
    == I.body.at([Json.str("body")], False{}, got) : Check.Read<Value.Json>}

def body_parsed(len, words, got, some, parsed):
  Equal.trans(Check.Read<Value.Json>, I.body.read(Bytes.Bytes{len, words}),
    I.body.at([Json.str("body")], U32.is_zero(len), got),
    I.body.at([Json.str("body")], False{}, got),
    Equal.cong(Maybe<&2, Value.Json>, Check.Read<Value.Json>,
      xx => I.body.at([Json.str("body")], U32.is_zero(len), xx),
      Json.parse_octets(len, words), got, parsed),
    Equal.cong(Bool, Check.Read<Value.Json>,
      xx => I.body.at([Json.str("body")], xx, got), U32.is_zero(len), False{},
      some))

def Laws.not_looked_at(_octets):
  {==}

def Laws.no_body(_name, _names, _words):
  {==}

def Laws.no_json(_name, _names, len, words, some, parsed):
  body_parsed(len, words, None{}, some, parsed)

def Laws.no_object(
  _name,
  _names,
  len,
  words,
  some,
  value,
  parsed,
  other
):
  +at = {Check.At{[Json.str("body")], value} : Check.At}
  %Equal.sym(Check.Read<Value.Json>, I.body.read(Bytes.Bytes{len, words}),
    I.body.at([Json.str("body")], False{}, Some{value}),
    body_parsed(len, words, Some{value}, some, parsed)) :
    {_ == Check.Wrong{Check.no.record(at)} : Check.Read<Value.Json>}
  %Equal.sym(Bool, Json.is_obj(value), False{}, other) :
    {Check.after(Value.Json, Check.none.if(_, _u => Check.no.record(at)),
      Check.Good{value})
      == Check.Wrong{Check.no.record(at)} : Check.Read<Value.Json>}
  {==}

def Laws.object_read(_name, _names, len, words, some, members, parsed):
  body_parsed(len, words, Some{Value.JObj{members}}, some, parsed)
