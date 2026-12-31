# A body whose octets say something that is no character is refused as no JSON
# (json_invalid), whatever the route takes from it: octets that are not UTF-8,
# and a `\u` escape that is half of a surrogate pair without its other half.
# Read with U+FFFD in its place, or kept as half a pair that no text of thalia
# can hold, it would hand a handler something the client didn't send. U+FFFD
# that was sent, well formed, is a character like any other.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ezjson@1.14.0.0/src/octets.bend as Octets
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/check.bend as Check
import ./defs/Errors.bend as Defs
import ./defs/Characters.bend as Chars
import ../src/unicode.bend as Unicode
import ../src/input.bend as I

# LAW: octets that say characters pass
law characters_pass:
  for pieces: List<&2, Chars.Piece>
  for +good: {Chars.all(pieces) == True{} : Bool}
  {Unicode.holds(Chars.render(pieces)) == True{} : Bool}

# LAW: and nothing else does
law only_characters_pass:
  for +octets: List<&2, U32>
  for +passed: {Unicode.holds(octets) == True{} : Bool}
  Chars.Said(octets)

# LAW: the body's words are looked through as their octets would be, and left as
# they are (internal: how `holds` is run)
law scanned_in_words:
  for +len: U32
  for words: Array<U32>
  {Unicode.scan(len, words) == (words, Unicode.holds(Octets.octets(len, words)))
    : Array<U32> & Bool}

# LAW: a body that says something else is no JSON
law bad_text_is_refused:
  for +name: String
  for +names: List<&2, String>
  for +len: U32
  for words: Array<U32>
  for +some: {U32.is_zero(len) == False{} : Bool}
  for +bad: {Unicode.holds(Octets.octets(len, words)) == False{} : Bool}
  {I.body.for(name <> names, Bytes.Bytes{len, words})
    == Check.Wrong{[Defs.error("json_invalid", [Json.str("body")],
      "JSON decode error", Json.obj([]))]} : Check.Read<Value.Json>}
