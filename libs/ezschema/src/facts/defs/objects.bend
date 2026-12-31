# What an object, or the members it is made of, has.
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import ../../object.bend as Object

# the first value of this name
def first_of(
  members: List<&2, Object.Member()>,
  +name: String
) -> Maybe<&2, Value.Json>:
  match members:
    case Nil{}:
      None{}
    case Con{(other, value), more}:
      Bool.pick(Maybe<&2, Value.Json>, String.eq(other, name), Some{value},  # noqa: C003 only proofs read it
        first_of(more, name))

# the names of an object's members
def names(object: Value.Json) -> List<&2, String>:
  match object:
    case Value.JObj{members}:
      names(members)
    case Value.JPair{name, _, more}:
      name <> names(more)
    case _:
      Nil{}

# the names of some members
def keys(members: List<&2, Object.Member()>) -> List<&2, String>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(name, _), more}:
      name <> keys(more)
