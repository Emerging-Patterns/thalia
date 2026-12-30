# A text is read as the value that the JSON in it is, and one that is no JSON is
# told that it is none.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../main.bend as E

# LAW: a text of some JSON is read as that
law json_read:
  for +shape: S.Shape
  for +txt: String
  for +value: Value.Json
  for +same: {Json.parse(txt) == Some{value} : Maybe<&2, Value.Json>}
  {E.parse(shape, txt) == E.read(shape, value) : E.Read(S.Of(shape))}

# LAW: any other text is told of
law no_json_told:
  for +shape: S.Shape
  for +txt: String
  for +same: {Json.parse(txt) == None{} : Maybe<&2, Value.Json>}
  {E.parse(shape, txt) == Fail{[Check.no_json(Nil{})]} : E.Read(S.Of(shape))}
