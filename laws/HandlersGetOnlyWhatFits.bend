# A handler runs only when all inputs of its route fit, on exactly the values
# that were read, one after the other in the order they are declared. When one
# doesn't fit it doesn't run, and the answer is 422 with all that is wrong. So
# a handler may take its inputs as they are: bounds, names and numbers hold.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/shape.bend as S
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/check.bend as Check
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/defs/reads.bend as Reads
import ./defs/Fits.bend as Defs
import ./defs/Media.bend as Media
import ../main.bend as T
import ../src/input.bend as I
import ../src/route.bend as R
import ../src/document.bend as D
import ../src/declared.bend as Declared

# LAW: a route does what `on` does, with its handler
law route_runs:
  for verb: String
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for handler: I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  {T.route(verb, path, id, says, inputs, status, answer, handler)
    == R.made(T.routed(Declared.refused(status, path, inputs, answer)),
      D.Doc{verb, path, id, says, inputs, status, answer, [], [], ""},
      asked => T.on(inputs, status, answer, handler, asked))
    : R.Route<T.routed(Declared.refused(status, path, inputs, answer))>}

# LAW: which is what follows from its inputs being read, unless the body's type
# refuses the request (OnlyJsonBodiesAreRead)
law on_read:
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for handler: I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  for path: List<&2, Qs.Kv()>
  for query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +len: U32
  for words: Array<U32>
  for +read: {Media.refused(inputs, len, headers) == False{} : Bool}
  {T.on(inputs, status, answer, handler,
      R.Asked{path, query, headers, Bytes.Bytes{len, words}})
    == T.run(inputs, status, answer, handler,
      I.given(inputs, path, query, headers, Bytes.Bytes{len, words}))
    : IO(R.Said)}

# LAW: values that were read of a request for a route that compiles all fit
law given_fits:
  for +route: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  for +values: I.Given(inputs)
  for +sound: {Declared.trouble(route, inputs, answer) == None{}
    : Maybe<&2, String>}
  for +good: {I.given(inputs, path, query, headers, body) == Check.Good{values}
    : Check.Read<I.Given(inputs)>}
  {Defs.fit.all(inputs, values) == True{} : Bool}

# LAW: when they are not read, something is told
law given_told:
  for +route: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  for +errors: List<&2, Value.Json>
  for +sound: {Declared.trouble(route, inputs, answer) == None{}
    : Maybe<&2, String>}
  for +wrong: {I.given(inputs, path, query, headers, body) == Check.Wrong{errors}
    : Check.Read<I.Given(inputs)>}
  {Reads.told(errors) == True{} : Bool}

# LAW: on values that were read the handler runs, and its answer is said
law good_runs:
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for handler: I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  for +values: I.Given(inputs)
  {T.run(inputs, status, answer, handler, Check.Good{values})
    == IO.bind(T.Reply<S.Of(answer)>, R.Said,
      I.run(inputs, IO(T.Reply<S.Of(answer)>), handler, values),
      reply => IO.pure(R.Said, T.said(status, answer, reply))) : IO(R.Said)}

# LAW: else it doesn't: the answer is 422 and all that is wrong, whatever the
# handler is
law wrong_stops:
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for handler: I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  for errors: List<&2, Value.Json>
  {T.run(inputs, status, answer, handler, Check.Wrong{errors})
    == IO.pure(R.Said, R.Refused{422, Json.arr(errors)}) : IO(R.Said)}

# LAW: a handler gets its first input first, then the others
law in_order:
  for place: I.Place
  for name: String
  for says: String
  for +presence: S.Presence
  for +shape: S.Shape
  for +more: List<&2, I.Input>
  for -A: Type
  for handler: I.Takes(
    I.Input{place, S.Field{name, says, presence, shape}} <> more, A)
  for +value: S.Held(presence, S.Of(shape))
  for +others: I.Given(more)
  {I.run(I.Input{place, S.Field{name, says, presence, shape}} <> more, A,
    handler, (value, others)) == I.run(more, A, handler(value), others) : A}
