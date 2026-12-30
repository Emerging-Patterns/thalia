# What is told of a request, word for word.
import Base
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value

# one thing that is wrong: `way` is where, the last step first
def error(
  kind: String,
  way: List<&2, Value.Json>,
  says: String,
  input: Value.Json
) -> Value.Json:
  Json.obj([("type", Json.str(kind)),
    ("loc", Json.arr(List.reverse(&2, Value.Json, way))),
    ("msg", Json.str(says)), ("input", input)])
