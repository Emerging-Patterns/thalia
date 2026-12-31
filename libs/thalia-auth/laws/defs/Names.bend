# The names of an object's members, in their order.
import Base
import ezjson@1.15.0.0/src/value.bend as Value

# the names of these members
def of(members: List<&2, Value.Member()>) -> List<&2, String>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(name, _), more}:
      name <> of(more)
