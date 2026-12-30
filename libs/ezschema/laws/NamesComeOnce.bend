# An object made of members has each name once, with the first value that is
# there for it.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../src/object.bend as Object
import ../src/facts/defs/objects.bend as Objects

# LAW: no name is in an object twice
law names_once:
  for +members: List<&2, Object.Member()>
  {Declared.distinct(Objects.names(Object.object(members))) == True{} : Bool}

# LAW: a name has the first value there is for it, and none when there is none
law first_kept:
  for +members: List<&2, Object.Member()>
  for +name: String
  {Check.member(Object.object(members), name)
    == Objects.first_of(members, name) : Maybe<&2, Value.Json>}
