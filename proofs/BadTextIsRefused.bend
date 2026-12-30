# proofs of laws/BadTextIsRefused.bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ezjson@1.14.0.0/src/octets.bend as Octets
import ezjson@1.14.0.0/src/facts/octets/held.bend as Held
import 0xaa99869ba421a12e3a77725fd6c81dfd/src/check.bend as Check
import ../laws/BadTextIsRefused.bend as Laws
import ../src/unicode.bend as U
import ../src/input.bend as I
import ./lemmas/Characters.bend as Chars
import ./lemmas/Spoken.bend as Spoken
import ./lemmas/Scanned.bend as Scanned

def Laws.characters_pass(pieces, good):
  Chars.accepted(pieces, good)

def Laws.only_characters_pass(octets, passed):
  Spoken.between(octets, Spoken.spoken(octets, U.Between{}, passed))

def Laws.scanned_in_words(len, words):
  Scanned.scanned(len, words, Held.is_held(words))

# what a body that says something else is parsed as
law unparsed:
  for +len: U32
  for words: Array<U32>
  for +bad: {U.holds(Octets.octets(len, words)) == False{} : Bool}
  {I.body.parsed(len, U.scan(len, words)) == None{} : Maybe<&2, Value.Json>}

def unparsed(len, words, bad):
  %Equal.sym(Array<U32> & Bool, U.scan(len, words), (words, U.holds(Octets.octets(len, words))),
    Scanned.scanned(len, words, Held.is_held(words))) : {I.body.parsed(len, _) == None{} : Maybe<&2, Value.Json>}
  %Equal.sym(Bool, U.holds(Octets.octets(len, words)), False{}, bad) :
    {I.body.json(_, len, words) == None{} : Maybe<&2, Value.Json>}
  {==}

def Laws.bad_text_is_refused(_name, _names, len, words, some, bad):
  Equal.trans(Check.Read<Value.Json>,
    I.body.at([Json.str("body")], U32.is_zero(len), I.body.parsed(len, U.scan(len, words))),
    I.body.at([Json.str("body")], False{}, I.body.parsed(len, U.scan(len, words))),
    I.body.at([Json.str("body")], False{}, None{}),
    Equal.cong(Bool, Check.Read<Value.Json>,
      x => I.body.at([Json.str("body")], x, I.body.parsed(len, U.scan(len, words))), U32.is_zero(len), False{}, some),
    Equal.cong(Maybe<&2, Value.Json>, Check.Read<Value.Json>,
      x => I.body.at([Json.str("body")], False{}, x), I.body.parsed(len, U.scan(len, words)), None{},
      unparsed(len, words, bad)))
