# A record that is written the common way is read straight from its text's
# octets, with no JSON value made (src/walk.bend). That changes nothing of what
# is read: what the walk takes is what the reading of the parsed text gives,
# and such a text's object has no member that the record doesn't name, and
# none twice. What the walk doesn't take, it says nothing of; the octets are
# given back as they were, for that reading.
#
# Internal: how much of JSON the walk takes may change. That what it takes is
# right doesn't.
import Base
import ezjson@1.14.0.0/main.bend as Ezjson
import ezjson@1.14.0.0/src/value.bend as Value
import ../src/shape.bend as S
import ../src/walk.bend as Walk
import ../src/facts/defs/walked.bend as Walked

# LAW: what the walk takes is what the reading of the parsed text gives
law walked_is_reading:
  for +shape: S.Shape
  for +len: U32
  for words: Array<U32>
  for way: List<&2, Value.Json>
  for left: Array<U32>
  for +value: S.Of(shape)
  for walked: {Walk.read(shape, len, words) == Walk.Took{left, Some{value}} : Walk.Took<S.Of(shape)>}
  {Walked.reading(shape, way, Ezjson.parse_octets(len, words)) == Some{value} : Maybe<&2, S.Of(shape)>}

# LAW: the walk gives the octets back as they were
law walk_leaves_words:
  for +shape: S.Shape
  for +len: U32
  for words: Array<U32>
  for left: Array<U32>
  for got: Maybe<&2, S.Of(shape)>
  for walked: {Walk.read(shape, len, words) == Walk.Took{left, got} : Walk.Took<S.Of(shape)>}
  {left == words : Array<U32>}
