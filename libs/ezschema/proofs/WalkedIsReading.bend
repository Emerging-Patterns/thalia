# proofs of laws/WalkedIsReading.bend. NOT COMPLETE: walked_is_reading is proven
# only under the two hypotheses of proofs/lemmas/WalkOpen.bend, and
# walk_leaves_words has no proof
import Base
import ezjson@1.13.0.0/main.bend as Ezjson
import ezjson@1.13.0.0/src/octets.bend as Octets
import ezjson@1.13.0.0/src/utf8.bend as Utf8
import ezjson@1.13.0.0/src/value.bend as Value
import ../laws/WalkedIsReading.bend as Laws
import ../laws/defs/Walked.bend as Walked
import ../src/declared.bend as Declared
import ../src/facts/bools.bend as Bools
import ../src/facts/turns.bend as Turns
import ../src/shape.bend as S
import ../src/walk.bend as Walk
import ./lemmas/Fits.bend as Fits
import ./lemmas/WalkOpen.bend as Open

# a walk that took a value was of a shape declared right
law walked_proper:
  for +proper: Bool
  for +shape: S.Shape
  for +len: U32
  for -words: Array<U32>
  for -left: Array<U32>
  for +value: S.Of(shape)
  for walked: {Walk.read.on(proper, shape, len, words) == Walk.Took{left, Some{value}} : Walk.Took<S.Of(shape)>}
  {proper == True{} : Bool}

# what a walk took, or nothing
def Holds(-A: Data, took: Walk.Took<A>) -> Type:
  match took:
    case Walk.Took{_, Some{_}}:
      Unit
    case Walk.Took{_, None{}}:
      Empty

# by the cases of proper: a shape declared otherwise is not walked
def walked_proper(proper, shape, len, words, left, value, walked):
  match proper:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool},
        %Equal.sym(Walk.Took<S.Of(shape)>, Walk.Took{words, None{}}, Walk.Took{left, Some{value}}, walked) :
          Holds(S.Of(shape), _)
        Unit{})

# laws/walked_is_reading, given what proofs/lemmas/WalkOpen.bend says is open
law walked_is_reading.given:
  for as_text: Open.AsText()
  for follows: Open.Follows()
  for +shape: S.Shape
  for +len: U32
  for words: Array<U32>
  for +way: List<&2, Value.Json>
  for left: Array<U32>
  for +value: S.Of(shape)
  for +walked: {Walk.read(shape, len, words) == Walk.Took{left, Some{value}} : Walk.Took<S.Of(shape)>}
  {Walked.reading(shape, way, Ezjson.parse_octets(len, words)) == Some{value} : Maybe<&2, S.Of(shape)>}

# by reading_fit
def walked_is_reading.given(as_text, follows, shape, len, words, way, left, value, walked):
  +proper = walked_proper(Declared.proper(shape), shape, len, words, left, value, walked)
  +fitted = follows(shape, len, words, left, value, walked)
  %Equal.sym(Maybe<&2, Value.Json>, Ezjson.parse_octets(len, words),
      Ezjson.parse(Utf8.text(Octets.octets(len, words))), as_text(len, words)) :
    {Walked.reading(shape, way, _) == Some{value} : Maybe<&2, S.Of(shape)>}
  Fits.reading_fit(shape, way, Ezjson.parse(Utf8.text(Octets.octets(len, words))), value, proper, fitted)
