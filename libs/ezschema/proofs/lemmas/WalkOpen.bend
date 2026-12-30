# NOT PROVEN. What laws/WalkedIsReading.bend still rests on, all of it here, as
# the two hypotheses under which proofs/WalkedIsReading.bend proves it.
import Base
import ezjson@1.10.0.0/main.bend as Ezjson
import ezjson@1.10.0.0/src/octets.bend as Octets
import ezjson@1.10.0.0/src/utf8.bend as Utf8
import ezjson@1.10.0.0/src/value.bend as Value
import ../../src/declared.bend as Declared
import ../../src/shape.bend as S
import ../../src/walk.bend as Walk
import ./Fit.bend as Fit

# ASSUMED: ezjson's own law OctetsReadAsText (its laws/octets_read), which the
# published package gives no proof of to import
def AsText() -> Type:
  @+len: U32 -> @-words: Array<U32>
    -> {Ezjson.parse_octets(len, words) == Ezjson.parse(Utf8.text(Octets.octets(len, words))) : Maybe<&2, Value.Json>}

# TODO: the walk follows the reader. What it takes, the reader parses, from the
# octets' text, to a value that the walk of a parsed value takes too (Fit)
def Follows() -> Type:
  @+shape: S.Shape -> @+len: U32 -> @-words: Array<U32> -> @-left: Array<U32> -> @+value: S.Of(shape)
    -> @walked: {Walk.read(shape, len, words) == Walk.Took{left, Some{value}} : Walk.Took<S.Of(shape)>}
    -> {Fit.fitted(shape, Ezjson.parse(Utf8.text(Octets.octets(len, words)))) == Some{value} : Maybe<&2, S.Of(shape)>}
