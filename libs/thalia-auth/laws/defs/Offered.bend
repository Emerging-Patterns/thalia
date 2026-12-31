# What an answer of the document offers its JSON to be, read back from the
# object that says it.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../../src/openapi.bend as Openapi

# the member of a name, of an object
def member(name: String, value: Value.Json) -> Maybe<&2, Value.Json>:
  Openapi.find(name, Json.members(value))

# the member of a name, of an object that was found
def inside(
  name: String,
  found: Maybe<&2, Value.Json>
) -> Maybe<&2, Value.Json>:
  match found:
    case None{}:
      None{}
    case Some{value}:
      member(name, value)

# the schema of an answer's JSON
def schema(answer: Value.Json) -> Maybe<&2, Value.Json>:
  inside("schema", inside("application/json", member("content", answer)))

# the schemas a value is one of, by `anyOf`
def any_of(shape: Value.Json) -> List<&2, Value.Json>:
  Json.items(Maybe.default(&2, Value.Json, member("anyOf", shape),
    Json.arr([])))
