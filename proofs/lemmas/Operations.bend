# The members of an operation, which are there or not.
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ../../src/document.bend as D
import ../../src/shape.bend as S

# the members of an operation, for texts and lists that are there or not
def members(
  id: String,
  has: Bool,
  says: String,
  params: List<&2, Value.Json>,
  fields: List<&2, S.Field>,
  responses: Value.Json
) -> List<&2, D.Member()>:
  ("operationId", Json.str(id)) <> List.concat(&2, D.Member(),
    [D.when(has, [("description", Json.str(says))]), D.given(params),
      D.body(fields), [("responses", responses)]])
