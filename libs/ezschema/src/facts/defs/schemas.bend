# The schemas of records, written as plainly as it goes, and the names of the
# shapes in a shape.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../../shape.bend as S
import ../../object.bend as Object
import ../../json_schema.bend as J

# each field by its name, with its schema and what it says
def fields_of(+refs: String, fields: List<&2, S.Field>) -> Value.Json:
  match fields:
    case Nil{}:
      Value.JNil{}
    case Con{S.Field{name, says, presence, +shape}, more}:
      Value.JPair{name,
        Object.extend(J.shown(S.sent(presence, shape),
          J.json_schema(refs, shape)),
          J.said(says)), fields_of(refs, more)}

# the names of the fields that have to be there
def needed_of(fields: List<&2, S.Field>) -> Value.Json:
  match fields:
    case Nil{}:
      Value.JNil{}
    case Con{S.Field{name, _, S.Needed{}, _}, more}:
      Value.JCons{Json.str(name), needed_of(more)}
    case Con{S.Field{_, _, S.Optional{}, _}, more}:
      needed_of(more)
    case Con{S.Field{_, _, S.Or{_}, _}, more}:
      needed_of(more)
    case Con{S.Field{_, _, S.Omittable{}, _}, more}:
      needed_of(more)

# the schema of an object with these fields, and more to say of it
def record_of(
  +refs: String,
  +fields: List<&2, S.Field>,
  more: Value.Json
) -> Value.Json:
  Value.JObj{Value.JPair{"type", Json.str("object"),
    Value.JPair{"properties", Value.JObj{fields_of(refs, fields)},
      Value.JPair{"required", Value.JArr{needed_of(fields)}, more}}}}

# the names of the shapes in a shape
def names_in(shape: S.Shape) -> List<&2, String>:
  match shape:
    case S.Many{of}:
      names_in(of)
    case S.Dict{of}:
      names_in(of)
    case S.Opt{of}:
      names_in(of)
    case S.Named{name, of}:
      name <> names_in(of)
    case S.Strict{of}:
      names_in(of)
    case S.Row{_, _, _, of, rest}:
      List.append(&2, String, names_in(of), names_in(rest))
    case _:
      Nil{}
