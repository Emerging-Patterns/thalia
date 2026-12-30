# what a body is parsed as, by whether its octets say only characters
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ezjson@1.14.0.0/src/octets.bend as Octets
import ezjson@1.14.0.0/src/facts/octets/held.bend as Held
import ../../src/unicode.bend as U
import ../../src/input.bend as I
import ./Scanned.bend as Scanned

# what the octets say decides whether they are read
def said(
  +len: U32,
  -words: Array<U32>,
  found: Held.Held(words),
  +ok: Bool,
  e: {U.holds(Octets.octets(len, words)) == ok : Bool}
) -> {I.body.parsed(len, U.scan(len, words)) == I.body.json(ok, len, words) : Maybe<&2, Value.Json>}:
  %Equal.sym(Array<U32> & Bool, U.scan(len, words), (words, U.holds(Octets.octets(len, words))),
    Scanned.scanned(len, words, found)) :
    {I.body.parsed(len, _) == I.body.json(ok, len, words) : Maybe<&2, Value.Json>}
  %Equal.sym(Bool, U.holds(Octets.octets(len, words)), ok, e) :
    {I.body.json(_, len, words) == I.body.json(ok, len, words) : Maybe<&2, Value.Json>}
  {==}

# octets that say only characters are parsed
def clean(
  +len: U32,
  words: Array<U32>,
  +got: Maybe<&2, Value.Json>,
  ok: {U.holds(Octets.octets(len, words)) == True{} : Bool},
  +parsed: {Json.parse_octets(len, words) == got : Maybe<&2, Value.Json>}
) -> {I.body.parsed(len, U.scan(len, words)) == got : Maybe<&2, Value.Json>}:
  Equal.trans(Maybe<&2, Value.Json>, I.body.parsed(len, U.scan(len, words)), Json.parse_octets(len, words), got,
    said(len, words, Held.is_held(words), True{}, ok), parsed)

# whether or not, what is no JSON is read as none
def none.on(
  ok: Bool,
  +len: U32,
  -words: Array<U32>,
  found: Held.Held(words),
  +e: {U.holds(Octets.octets(len, words)) == ok : Bool},
  parsed: {Json.parse_octets(len, words) == None{} : Maybe<&2, Value.Json>}
) -> {I.body.parsed(len, U.scan(len, words)) == None{} : Maybe<&2, Value.Json>}:
  match ok:
    case True{}:
      Equal.trans(Maybe<&2, Value.Json>, I.body.parsed(len, U.scan(len, words)), Json.parse_octets(len, words),
        None{}, said(len, words, found, True{}, e), parsed)
    case False{}:
      said(len, words, found, False{}, e)

# of a body whose words some tree says
def none.held(
  +len: U32,
  +tree: Held.Tree,
  parsed: {Json.parse_octets(len, Held.held(tree)) == None{} : Maybe<&2, Value.Json>}
) -> {I.body.parsed(len, U.scan(len, Held.held(tree))) == None{} : Maybe<&2, Value.Json>}:
  none.on(U.holds(Octets.octets(len, Held.held(tree))), len, Held.held(tree), (tree, {==}), {==}, parsed)

# of any array
def none.of(
  +len: U32,
  -words: Array<U32>,
  found: Held.Held(words)
) -> ({Json.parse_octets(len, words) == None{} : Maybe<&2, Value.Json>} ->
  {I.body.parsed(len, U.scan(len, words)) == None{} : Maybe<&2, Value.Json>}):
  (+tree, same) = found
  %same : ({Json.parse_octets(len, _) == None{} : Maybe<&2, Value.Json>}
    -> {I.body.parsed(len, U.scan(len, _)) == None{} : Maybe<&2, Value.Json>})
  parsed => none.held(len, tree, parsed)

# so what is no JSON stays none
def none(
  +len: U32,
  words: Array<U32>,
  parsed: {Json.parse_octets(len, words) == None{} : Maybe<&2, Value.Json>}
) -> {I.body.parsed(len, U.scan(len, words)) == None{} : Maybe<&2, Value.Json>}:
  none.of(len, words, Held.is_held(words))(parsed)
