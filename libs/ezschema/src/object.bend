# Objects made of members, some of which may have the same name.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ./declared.bend as Declared

# a member of an object: its name and its value
def Member() -> Data:
  Sigma<&2, &2, String, _ => Value.Json>

# members with one more before them, or not
def cell(
  had: Bool,
  name: String,
  value: Value.Json,
  more: Value.Json
) -> Value.Json:
  match had:
    case True{}:
      more
    case False{}:
      Value.JPair{name, value, more}

# members in this order, but for those of a name there has been
def cells(members: List<&2, Member()>, +had: List<&2, String>) -> Value.Json:
  match members:
    case Nil{}:
      Value.JNil{}
    case Con{(+name, value), more}:
      cell(Declared.has(name, had), name, value, cells(more, name <> had))

# an object of members in this order; a later one of the same name is left out
def object(members: List<&2, Member()>) -> Value.Json:
  Value.JObj{cells(members, Nil{})}

# members with these after them
def ending(members: Value.Json, more: Value.Json) -> Value.Json:
  match members:
    case Value.JPair{name, value, rest}:
      Value.JPair{name, value, ending(rest, more)}
    case _:
      more

# an object with more members at its end
def extend(obj: Value.Json, more: List<&2, Member()>) -> Value.Json:
  match obj:
    case Value.JObj{members}:
      Value.JObj{ending(members, cells(more, Nil{}))}
    case obj:
      obj
