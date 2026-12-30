# proofs of laws/WrittenValuesReadBack.bend
import Base
import ezjson@1.8.0.0/src/value.bend as Value
import ../laws/WrittenValuesReadBack.bend as Laws
import ../src/shape.bend as S
import ../src/check.bend as Check
import ./lemmas/Digits.bend as Digits
import ./lemmas/Reads.bend as Reads
import ./lemmas/RoundTrip.bend as RoundTrip
import ./lemmas/Writes.bend as Writes

def Laws.value_back(shape, value, way, proper, fit, plain):
  +ats = {[Check.At{way, S.json(shape, value)}] : List<&2, Check.At>}
  Reads.reads_good(shape, ats, [value], RoundTrip.written(shape, [value], ats,
    proper, fit, plain, Equal.sym(List<&2, Value.Json>,
      S.write(shape, [value]), [S.json(shape, value)],
      Writes.write_one(shape, value))))

def Laws.digits_back(size):
  Digits.plus_back(size)

def Laws.minus_back(size):
  Digits.minus_back(size)
