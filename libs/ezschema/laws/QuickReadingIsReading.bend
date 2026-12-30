# JSON that fits as it is, is read without the way to each value and the rest
# that an error is told with (src/quick.bend). That changes nothing of what is
# read or told: what the quick reading takes is what `read` of src/check.bend
# reads, wherever the JSON is, and what it doesn't take is read by that.
#
# Internal: how much of the JSON the quick reading takes may change. That what
# it takes is right doesn't.
import Base
import ezjson@1.13.0.0/src/value.bend as Value
import ../src/facts/round_trip.bend as RoundTrip
import ../src/check.bend as Check
import ../src/quick.bend as Quick
import ../src/shape.bend as S

# LAW: a field is read as `Check.field` reads it, or told of as that tells it
law field_same:
  for +presence: S.Presence
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +input: Value.Json
  {Quick.field(presence, shape, way, got, input)
    == Check.field(presence, shape, way, got, input)
    : Check.Read<S.Held(presence, S.Of(shape))>}

# LAW: values that are read quickly are those that are read
law read_same:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +values: List<&2, S.Of(shape)>
  for +quick: {Quick.read(shape, RoundTrip.values.of(ats)) == Some{values}
    : Maybe<&2, List<&2, S.Of(shape)>>}
  {Check.read(shape, ats) == Check.Good{values}
    : Check.Read<List<&2, S.Of(shape)>>}

# LAW: a value is read as `Check.read` reads it, or told of as that tells it
law value_same:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +json: Value.Json
  {Quick.value(shape, way, json)
    == Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}]))
    : Check.Read<S.Of(shape)>}
