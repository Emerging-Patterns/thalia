# What a route answers with its own status is read back as values of its answer's
# shape, so that a client can rely on the document. The types of a handler's
# answer already see to most of it; what they don't see is a text that is none
# of a shape's names or lacks its form, a number out of its bounds or whose digits are no number,
# and an `object()` that is none. Such an answer isn't sent: the client gets 500
# and what is wrong with it. A status without a body has nothing sent
# (RepliesFitTheirStatus), but its answer is held against its shape all the
# same. An answer in which an `any()` or an `object()` holds what is no JSON
# value isn't sent either, and the laws below are of the others
# (laws/OnlyJsonIsSent.bend).
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xaa99869ba421a12e3a77725fd6c81dfd/src/facts/defs/values.bend as Values
import 0xaa99869ba421a12e3a77725fd6c81dfd/src/shape.bend as S
import 0xaa99869ba421a12e3a77725fd6c81dfd/src/check.bend as Check
import 0xaa99869ba421a12e3a77725fd6c81dfd/src/declared.bend as Shapes
import ../main.bend as T
import ../src/route.bend as R
import ../src/value.bend as V

# LAW: a value that fits is sent, with the status of the route
law fitting_sent:
  for +status: U32
  for +answer: S.Shape
  for +value: S.Of(answer)
  for +proper: {Shapes.proper(answer) == True{} : Bool}
  for +fit: {Values.fit(answer, [value]) == True{} : Bool}
  for +plain: {Values.plain(answer, [value]) == True{} : Bool}
  for +json: {V.fit(V.loose(answer), S.json(answer, value)) == True{} : Bool}
  {T.said(status, answer, T.Ok{value}) == R.Said{status, S.json(answer, value)}
    : R.Said}

# LAW: one that isn't read as its shape is not: 500, and what is wrong
law unfit_refused:
  for +status: U32
  for +answer: S.Shape
  for +value: S.Of(answer)
  for +errors: List<&2, Value.Json>
  for +wrong: {Check.read(answer,
    [Check.At{[Json.str("response")], S.json(answer, value)}])
    == Check.Wrong{errors} : Check.Read<List<&2, S.Of(answer)>>}
  for +json: {V.fit(V.loose(answer), S.json(answer, value)) == True{} : Bool}
  {T.said(status, answer, T.Ok{value})
    == R.Said{500, R.detail(Json.arr(errors))} : R.Said}

# LAW: what is sent is what was read, and that fits
law sent_fits:
  for +status: U32
  for +answer: S.Shape
  for +value: S.Of(answer)
  for +values: List<&2, S.Of(answer)>
  for +proper: {Shapes.proper(answer) == True{} : Bool}
  for +good: {Check.read(answer,
    [Check.At{[Json.str("response")], S.json(answer, value)}])
    == Check.Good{values} : Check.Read<List<&2, S.Of(answer)>>}
  for +json: {V.fit(V.loose(answer), S.json(answer, value)) == True{} : Bool}
  ({T.said(status, answer, T.Ok{value})
      == R.Said{status, S.json(answer, value)} : R.Said}
    & {Values.fit(answer, values) == True{} : Bool})

# LAW: a refusal is its status and its reason
law no_said:
  for +status: U32
  for +answer: S.Shape
  for +refused: U32
  for why: String
  {T.said(status, answer, T.No{refused, why})
    == R.Said{refused, R.detail(Json.str(why))} : R.Said}
