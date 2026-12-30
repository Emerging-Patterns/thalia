# The members of an operation, which are there or not.
import Base
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value
import 0xbb8941e8be1e8ac1c86d6581d97b5d51/src/shape.bend as S
import 0xbb8941e8be1e8ac1c86d6581d97b5d51/src/object.bend as Object
import 0xbb8941e8be1e8ac1c86d6581d97b5d51/src/json_schema.bend as J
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
