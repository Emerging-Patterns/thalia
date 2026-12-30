# proofs of laws/AnswersFitTheirShape.bend
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ../laws/AnswersFitTheirShape.bend as Laws
import ../laws/ReadValuesFit.bend as FitLaws
import ../laws/WrittenValuesReadBack.bend as WrittenLaws
import ../main.bend as T
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/route.bend as R
import ./ReadValuesFit.bend as Fit
import ./WrittenValuesReadBack.bend as Written

# what is said follows from what was read
law said_read:
  for +status: U32
  for +answer: S.Shape
  for +value: S.Of(answer)
  for +read: Check.Read<List<&2, S.Of(answer)>>
  for +same: {Check.read(answer,
    [Check.At{[Json.str("response")], S.json(answer, value)}]) == read
    : Check.Read<List<&2, S.Of(answer)>>}
  {T.said(status, answer, T.Ok{value}) == T.sent(List<&2, S.Of(answer)>, status,
    S.json(answer, value), read) : R.Said}

def said_read(status, answer, value, read, same):
  Equal.cong(Check.Read<List<&2, S.Of(answer)>>, R.Said,
    xx => T.sent(List<&2, S.Of(answer)>, status, S.json(answer, value), xx),
    Check.read(answer,
      [Check.At{[Json.str("response")], S.json(answer, value)}]), read, same)

def Laws.fitting_sent(status, answer, value, proper, fit, plain):
  said_read(status, answer, value, Check.Good{[value]},
    WrittenLaws.value_back(answer, value, [Json.str("response")], proper, fit,
      plain))

def Laws.unfit_refused(status, answer, value, errors, wrong):
  said_read(status, answer, value, Check.Wrong{errors}, wrong)

def Laws.sent_fits(status, answer, value, values, proper, good):
  (said_read(status, answer, value, Check.Good{values}, good),
    FitLaws.read_fits(answer,
      [Check.At{[Json.str("response")], S.json(answer, value)}], values, proper,
      good))

def Laws.no_said(_status, _answer, _refused, _why):
  {==}
