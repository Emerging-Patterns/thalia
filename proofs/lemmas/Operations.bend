# The members of an operation, which are there or not.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0x79cd39890be47efdf555c25c8fdbfe55/src/shape.bend as S
import 0x79cd39890be47efdf555c25c8fdbfe55/src/object.bend as Object
import 0x79cd39890be47efdf555c25c8fdbfe55/src/json_schema.bend as J
import 0x79cd39890be47efdf555c25c8fdbfe55/src/facts/defs/objects.bend as Members
import ../../src/document.bend as D

# the members of an operation after its name for programs, for texts and lists
# that are there or not
def members(
  has: Bool,
  says: String,
  params: List<&2, Value.Json>,
  fields: List<&2, S.Field>,
  responses: Value.Json
) -> List<&2, Object.Member()>:
  List.concat(&2, Object.Member(), [J.when(has, [("description", Json.str(says))]),
    D.given(params), D.body(fields), [("responses", responses)]])

# a member of another name, or none, before others is passed over
law past_id:
  for +named: Bool
  for +id: String
  for +more: List<&2, Object.Member()>
  for +name: String
  for +differ: {String.eq("operationId", name) == False{} : Bool}
  {Members.first_of(List.append(&2, Object.Member(),
      J.when(named, [("operationId", Json.str(id))]), more), name)
    == Members.first_of(more, name) : Maybe<&2, Value.Json>}

def past_id(named, id, more, name, differ):
  match named:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, String.eq("operationId", name), False{}, differ) :
        {Bool.pick(Maybe<&2, Value.Json>, _, Some{Json.str(id)},
            Members.first_of(more, name))
          == Members.first_of(more, name) : Maybe<&2, Value.Json>}
      {==}
