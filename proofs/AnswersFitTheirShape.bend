# proofs of laws/AnswersFitTheirShape.bend
import Base
import ezjson@1.14.0.0/main.bend as Json
import 0xe874da84a0dd8fc9b3f85409223eca65/src/shape.bend as S
import 0xe874da84a0dd8fc9b3f85409223eca65/src/check.bend as Check
import 0xe874da84a0dd8fc9b3f85409223eca65/src/facts.bend as Facts
import 0xe874da84a0dd8fc9b3f85409223eca65/src/sure.bend as Sure
import ../laws/AnswersFitTheirShape.bend as Laws
import ../main.bend as T
import ../src/route.bend as R
import ../src/value.bend as V

# what isn't read again is what reading it says
law held_read:
  for +sure: Bool
  for +status: U32
  for +answer: S.Shape
  for +value: S.Of(answer)
  for +same: {Sure.sure(answer) == sure : Bool}
  {T.held(sure, status, answer, S.json(answer, value))
    == T.sent(List<&2, S.Of(answer)>, status, S.json(answer, value),
      Check.read(answer, [Check.At{[Json.str("response")],
        S.json(answer, value)}])) : R.Said}

# by the cases of sure, with ezschema's sure_back
def held_read(sure, status, answer, value, same):
  match sure:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Check.Read<List<&2, S.Of(answer)>>, Check.read(answer,
        [Check.At{[Json.str("response")], S.json(answer, value)}]),
        Check.Good{[value]},
        Facts.sure_back(answer, value, [Json.str("response")], same)) :
        {R.Said{status, S.json(answer, value)}
          == T.sent(List<&2, S.Of(answer)>, status, S.json(answer, value), _)
          : R.Said}
      {==}

# what is said follows from what was read
law said_read:
  for +status: U32
  for +answer: S.Shape
  for +value: S.Of(answer)
  for +read: Check.Read<List<&2, S.Of(answer)>>
  for +same: {Check.read(answer,
    [Check.At{[Json.str("response")], S.json(answer, value)}]) == read
    : Check.Read<List<&2, S.Of(answer)>>}
  for +json: {V.fit(V.loose(answer), S.json(answer, value)) == True{} : Bool}
  {T.said(status, answer, T.Ok{value}) == T.sent(List<&2, S.Of(answer)>, status,
    S.json(answer, value), read) : R.Said}

# from held_read
def said_read(status, answer, value, read, same, json):
  %Equal.sym(Bool, V.fit(V.loose(answer), S.json(answer, value)), True{},
    json) : {T.judged(_, status, answer, S.json(answer, value))
    == T.sent(List<&2, S.Of(answer)>, status, S.json(answer, value), read)
    : R.Said}
  %same : {T.held(Sure.sure(answer), status, answer, S.json(answer, value))
    == T.sent(List<&2, S.Of(answer)>, status, S.json(answer, value), _)
    : R.Said}
  held_read(Sure.sure(answer), status, answer, value, {==})

def Laws.fitting_sent(status, answer, value, proper, fit, plain, json):
  said_read(status, answer, value, Check.Good{[value]},
    Facts.value_back(answer, value, [Json.str("response")], proper, fit,
      plain), json)

def Laws.unfit_refused(status, answer, value, errors, wrong, json):
  said_read(status, answer, value, Check.Wrong{errors}, wrong, json)

def Laws.sent_fits(status, answer, value, values, proper, good, json):
  (said_read(status, answer, value, Check.Good{values}, good, json),
    Facts.read_fits(answer,
      [Check.At{[Json.str("response")], S.json(answer, value)}], values, proper,
      good))

def Laws.no_said(_status, _answer, _refused, _why):
  {==}
