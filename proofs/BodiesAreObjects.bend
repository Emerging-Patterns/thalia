# proofs of laws/BodiesAreObjects.bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ezjson@1.15.0.0/src/octets.bend as Octets
import ../src/unicode.bend as U
import 0xb8685a1199becb25163d4313eaae360a/src/check.bend as Check
import ../laws/BodiesAreObjects.bend as Laws
import ../src/input.bend as I
import ./lemmas/Parsed.bend as Parsed

# a body that has octets is read as what they are parsed as
law body_parsed:
  for +len: U32
  for -words: Array<U32>
  for +got: Maybe<&2, Value.Json>
  for +some: {U32.is_zero(len) == False{} : Bool}
  for +parsed: {I.body.parsed(len, U.scan(len, words)) == got : Maybe<&2, Value.Json>}
  {I.body.read(Bytes.Bytes{len, words})
    == I.body.at([Json.str("body")], False{}, got) : Check.Read<Value.Json>}

def body_parsed(len, words, got, some, parsed):
  Equal.trans(Check.Read<Value.Json>, I.body.read(Bytes.Bytes{len, words}),
    I.body.at([Json.str("body")], U32.is_zero(len), got),
    I.body.at([Json.str("body")], False{}, got),
    Equal.cong(Maybe<&2, Value.Json>, Check.Read<Value.Json>,
      xx => I.body.at([Json.str("body")], U32.is_zero(len), xx),
      I.body.parsed(len, U.scan(len, words)), got, parsed),
    Equal.cong(Bool, Check.Read<Value.Json>,
      xx => I.body.at([Json.str("body")], xx, got), U32.is_zero(len), False{},
      some))

# a body that isn't there is missing, whatever nothing is parsed as
def missing(
  got: Maybe<&2, Value.Json>
) -> {I.body.at([Json.str("body")], True{}, got) == Check.Wrong{[Check.missing([Json.str("body")], Json.null())]} :
  Check.Read<Value.Json>}:
  match got:
    case None{}:
      {==}
    case Some{_}:
      {==}

def Laws.not_looked_at(_octets):
  {==}

def Laws.no_body(_name, _names, words):
  missing(I.body.parsed(0, U.scan(0, words)))

def Laws.no_json(_name, _names, len, words, some, parsed):
  body_parsed(len, words, None{}, some, Parsed.none(len, words, parsed))

def Laws.no_object(
  _name,
  _names,
  len,
  words,
  some,
  value,
  said,
  parsed,
  other
):
  +at = {Check.At{[Json.str("body")], value} : Check.At}
  %Equal.sym(Check.Read<Value.Json>, I.body.read(Bytes.Bytes{len, words}),
    I.body.at([Json.str("body")], False{}, Some{value}),
    body_parsed(len, words, Some{value}, some, Parsed.clean(len, words, Some{value}, said, parsed))) :
    {_ == Check.Wrong{Check.no.record(at)} : Check.Read<Value.Json>}
  %Equal.sym(Bool, Json.is_obj(value), False{}, other) :
    {Check.after(Value.Json, Check.none.if(_, _u => Check.no.record(at)),
      Check.Good{value})
      == Check.Wrong{Check.no.record(at)} : Check.Read<Value.Json>}
  {==}

def Laws.object_read(_name, _names, len, words, some, members, said, parsed):
  body_parsed(len, words, Some{Value.JObj{members}}, some,
    Parsed.clean(len, words, Some{Value.JObj{members}}, said, parsed))
