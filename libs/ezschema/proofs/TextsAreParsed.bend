# proofs of laws/TextsAreParsed.bend
import Base
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value
import ../laws/TextsAreParsed.bend as Laws
import ../main.bend as E
import ../src/shape.bend as S

def Laws.json_read(shape, txt, value, same):
  Equal.cong(Maybe<&2, Value.Json>, E.Read(S.Of(shape)),
    xx => E.parse.on(shape, xx), Json.parse(txt), Some{value}, same)

def Laws.no_json_told(shape, txt, same):
  Equal.cong(Maybe<&2, Value.Json>, E.Read(S.Of(shape)),
    xx => E.parse.on(shape, xx), Json.parse(txt), None{}, same)
