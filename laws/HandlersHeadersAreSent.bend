# A handler puts headers on its answer, a refusal too, with
# `T.with_headers(A, headers, reply)`. They are sent after thalia's own
# `content-type`, as given and in their order, a name that comes twice twice.
# Headers on a reply that has some come first, and `T.then` keeps those of an
# earlier step before those of a later one, also when that one refuses.
#
# One that can't be sent makes the answer a 500 with none of them: a name that
# is no token, or is `content-type`, `content-length`, `transfer-encoding`,
# `connection`, `keep-alive`, `upgrade`, `te` or `trailer` in any letters, or
# a value with a control character other than a tab. Characters beyond ASCII
# are sent, as UTF-8. An answer that thalia makes a 500 because it isn't of its
# shape has none of them either.
#
# A reply without headers is answered as before (AnswersFitTheirShape).
import Base
import ezhttp@0.53.0.0/src/http.bend as Http
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/shape.bend as S
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/check.bend as Check
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/declared.bend as Shapes
import ./defs/Headers.bend as Defs
import ../main.bend as T
import ../src/route.bend as R
import ../src/value.bend as V

# LAW: headers that may be sent are written as given, after thalia's own, and
# nothing else of the reply changes
law given_sent:
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +body: Value.Json
  for +may: {Defs.all(headers) == True{} : Bool}
  for +one: {Defs.status(status) == True{} : Bool}
  {R.reply(R.Headed{headers, status, body})
    == Defs.adorned(R.reply(R.Said{status, body}), headers) : Http.Reply}

# LAW: one that may not makes the answer a 500 with none of them
law bad_refused:
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +body: Value.Json
  for +bad: {Defs.all(headers) == False{} : Bool}
  {R.reply(R.Headed{headers, status, body}) == Http.Reply{500,
    [Http.H{"content-type", "application/json"}],
    Json.print(R.detail(Json.str("A header of the answer can't be sent")))}
    : Http.Reply}

# LAW: a status that is none is a 500 as without headers, and has none
law no_status_bare:
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +body: Value.Json
  for +may: {Defs.all(headers) == True{} : Bool}
  for +none: {Defs.status(status) == False{} : Bool}
  {R.reply(R.Headed{headers, status, body})
    == R.reply(R.Said{status, body}) : Http.Reply}

# LAW: a refusal has the headers put on it
law refusal_headed:
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +answer: S.Shape
  for +refused: U32
  for +why: String
  {T.said(status, answer, T.with_headers(S.Of(answer), headers,
      T.No{refused, why}))
    == R.Headed{headers, refused, R.detail(Json.str(why))} : R.Said}

# LAW: so has a value that is read as its shape
law value_headed:
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +answer: S.Shape
  for +value: S.Of(answer)
  for +values: List<&2, S.Of(answer)>
  for +proper: {Shapes.proper(answer) == True{} : Bool}
  for +good: {Check.read(answer,
    [Check.At{[Json.str("response")], S.json(answer, value)}])
    == Check.Good{values} : Check.Read<List<&2, S.Of(answer)>>}
  for +json: {V.fit(V.loose(answer), S.json(answer, value)) == True{} : Bool}
  {T.said(status, answer, T.with_headers(S.Of(answer), headers, T.Ok{value}))
    == R.Headed{headers, status, S.json(answer, value)} : R.Said}

# LAW: one that isn't is a 500 without them
law unfit_bare:
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +answer: S.Shape
  for +value: S.Of(answer)
  for +errors: List<&2, Value.Json>
  for +wrong: {Check.read(answer,
    [Check.At{[Json.str("response")], S.json(answer, value)}])
    == Check.Wrong{errors} : Check.Read<List<&2, S.Of(answer)>>}
  for +json: {V.fit(V.loose(answer), S.json(answer, value)) == True{} : Bool}
  {T.said(status, answer, T.with_headers(S.Of(answer), headers, T.Ok{value}))
    == R.Said{500, R.detail(Json.arr(errors))} : R.Said}

# LAW: nor has one that is no JSON value
law no_json_bare:
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +answer: S.Shape
  for +value: S.Of(answer)
  for +none: {V.fit(V.loose(answer), S.json(answer, value)) == False{} : Bool}
  {T.said(status, answer, T.with_headers(S.Of(answer), headers, T.Ok{value}))
    == T.said(status, answer, T.Ok{value}) : R.Said}

# LAW: headers on a reply that has some come before them
law outer_first:
  for +outer: List<&2, Defs.Field()>
  for +inner: List<&2, Defs.Field()>
  for +status: U32
  for +answer: S.Shape
  for +reply: T.Reply<S.Of(answer)>
  {T.said(status, answer, T.with_headers(S.Of(answer), outer,
      T.with_headers(S.Of(answer), inner, reply)))
    == T.said(status, answer, T.with_headers(S.Of(answer),
      List.append(&2, Defs.Field(), outer, inner), reply)) : R.Said}

# LAW: `then` gives the headers of the step before to what the next one answers
law then_keeps:
  for -A: Data
  for -B: Data
  for +headers: List<&2, Defs.Field()>
  for reply: T.Reply<A>
  for go: A -> IO(T.Reply<B>)
  {T.then.on(A, B, T.with_headers(A, headers, reply), go)
    == IO.bind(T.Reply<B>, T.Reply<B>, T.then.on(A, B, reply, go),
      later => IO.pure(T.Reply<B>, T.with_headers(B, headers, later)))
    : IO(T.Reply<B>)}
