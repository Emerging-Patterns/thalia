# A path is a route's when it has as many parts between its slashes and each is
# the route's: the same text, or for a `{name}` any text but an empty one, which
# is then what the request gives for that name. A part is compared as it was
# before it was percent-encoded, so that an encoded slash stays in its part.
import Base
import ezhttp@0.46.0.0/src/qs.bend as Qs
import ../src/declared.bend as Declared
import ../src/route.bend as R

# LAW: a part for an input goes with its name, before those after it
law input_part:
  for +want: String
  for +got: String
  for +route: List<&2, String>
  for +parts: List<&2, String>
  for +pairs: List<&2, Qs.Kv()>
  for +slot: {Declared.is_slot(want) == True{} : Bool}
  for +full: {String.is_empty(got) == False{} : Bool}
  for +rest: {R.slots(route, parts) == Some{pairs}
    : Maybe<&2, List<&2, Qs.Kv()>>}
  {R.slots(want <> route, got <> parts)
    == Some{(Declared.slot(want), got) <> pairs}
    : Maybe<&2, List<&2, Qs.Kv()>>}

# LAW: an empty one is none
law empty_part:
  for +want: String
  for +route: List<&2, String>
  for +parts: List<&2, String>
  for +slot: {Declared.is_slot(want) == True{} : Bool}
  {R.slots(want <> route, "" <> parts) == None{}
    : Maybe<&2, List<&2, Qs.Kv()>>}

# LAW: any other part has to be the same text, and gives nothing
law same_part:
  for +want: String
  for +route: List<&2, String>
  for +parts: List<&2, String>
  for +slot: {Declared.is_slot(want) == False{} : Bool}
  {R.slots(want <> route, want <> parts) == R.slots(route, parts)
    : Maybe<&2, List<&2, Qs.Kv()>>}

# LAW: of another text the path is not the route's
law other_part:
  for +want: String
  for +got: String
  for +route: List<&2, String>
  for +parts: List<&2, String>
  for +slot: {Declared.is_slot(want) == False{} : Bool}
  for +other: {String.eq(want, got) == False{} : Bool}
  {R.slots(want <> route, got <> parts) == None{}
    : Maybe<&2, List<&2, Qs.Kv()>>}

# LAW: nor is it with a part too many or too few
law as_many_parts:
  for +part: String
  for +more: List<&2, String>
  ({R.slots(part <> more, Nil{}) == None{} : Maybe<&2, List<&2, Qs.Kv()>>}
    & {R.slots(Nil{}, part <> more) == None{} : Maybe<&2, List<&2, Qs.Kv()>>})

# LAW: a part is decoded after the path is split
law part_decoded:
  for +part: String
  for +more: List<&2, String>
  {R.parts(part <> more) == Qs.unquote(part) <> R.parts(more)
    : List<&2, String>}
