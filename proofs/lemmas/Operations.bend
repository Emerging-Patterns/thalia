# The members of an operation, which are there or not.
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import 0xc259229dd9d8f2f10981fa3924ee5729/src/shape.bend as S
import 0xc259229dd9d8f2f10981fa3924ee5729/src/object.bend as Object
import 0xc259229dd9d8f2f10981fa3924ee5729/src/json_schema.bend as J
import ../../src/document.bend as D

# the members of an operation, for texts and lists that are there or not
def members(
  id: String,
  has: Bool,
  says: String,
  params: List<&2, Value.Json>,
  fields: List<&2, S.Field>,
  responses: Value.Json
) -> List<&2, Object.Member()>:
  ("operationId", Json.str(id)) <> List.concat(&2, Object.Member(),
    [J.when(has, [("description", Json.str(says))]), D.given(params),
      D.body(fields), [("responses", responses)]])
