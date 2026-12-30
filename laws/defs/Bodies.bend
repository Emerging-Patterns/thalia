# The members of a body.
import Base
import ezjson@1.8.0.0/src/value.bend as Value
import ../../src/declared.bend as Declared

# whether every member of an object has one of these names
def all_known(body: Value.Json, +known: List<&2, String>) -> Bool:
  match body:
    case Value.JObj{members}:
      all_known(members, known)
    case Value.JPair{+key, _, more}:
      Bool.and(List.contains(~String, ~String.eq, known, key),
        all_known(more, known))
    case Value.JBind{src, n, _, more}:
      Bool.and(
        List.contains(~String, ~String.eq, known, Value.span.text(src, n)),
        all_known(more, known))
    case _:
      True{}
