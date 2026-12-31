# A route made with `route_for` reads its need's inputs from a request before
# anything of its own. When a header of one of them comes twice, whatever the
# two say, or when the inputs don't all fit, the answer is the need's `missing`
# refusal. Otherwise `find` gets them, and its refusal is the answer, with the
# headers put on it. In each of these cases the handler doesn't run and the
# route's own inputs are not looked at: a request without a user and with a bad
# body is a 401. Only a value that `find` gave gets to the handler, exactly as
# given, and from there the route does with the request what a route of the same
# inputs does. A route that compiles has its own inputs declared as such a
# route's, so what HandlersGetOnlyWhatFits says of them holds, the need's inputs
# fit what `find` takes, and none of them is in the body. In the document the
# route has the need's inputs before its own and the need's refusals. A route
# without a need is as it was. The need's refusals are refusals like a
# handler's: with `serve_errors` they are sent in the app's shape with their
# status and headers, and without it as ErrorsTakeTheAppsShape says
# (`written_as_before`).
#
# Not promised: that the document's 422 can be given by a route whose only
# inputs are its need's; it can't. Headers put on a value by `find` are not
# sent. What `find` decides is the program's.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x1d969078bbb1eeb313c5a7038755bf9a/main.bend as E
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/shape.bend as S
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/check.bend as Check
import ./defs/Needs.bend as Defs
import ../main.bend as T
import ../src/input.bend as I
import ../src/route.bend as R
import ../src/document.bend as D
import ../src/declared.bend as Declared
import ../src/headers.bend as Headers

# LAW: the route is told of with the need's inputs before its own and the need's
# refusals, and it reads the need first; what comes after is the route's own
# `on`, with the handler of the found value
law need_route:
  for -A: Data
  for +needed: List<&2, I.Input>
  for +missing: Declared.Refusal()
  for +others: List<&2, Declared.Refusal()>
  for find: I.Takes(needed, IO(T.Reply<A>))
  for verb: String
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for handler: @+value: A -> I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  {T.route_for(A, T.Needs{needed, missing, others, find}, verb, path, id, says,
      inputs, status, answer, handler)
    == R.made(T.Needing(A, T.Needs{needed, missing, others, find}, status,
        path, inputs, answer),
      D.Doc{verb, path, id, says,
        List.append(&2, I.Input, needed, inputs), status, answer,
        missing <> others, [], ""},
      asked => T.needing(A, needed, missing, find, asked,
        value => rest => T.on(inputs, status, answer, handler(value), rest)))
    : R.Route<T.Needing(A, T.Needs{needed, missing, others, find}, status, path,
      inputs, answer)>}

# LAW: a header of the need that comes twice is refused as a missing one,
# whatever the two say and whatever the handler, the route's inputs and the body
# are
law twice_refused:
  for -A: Data
  for +needed: List<&2, I.Input>
  for +missing: Declared.Refusal()
  for +others: List<&2, Declared.Refusal()>
  for find: I.Takes(needed, IO(T.Reply<A>))
  for verb: String
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for handler: @+value: A -> I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  for parts: List<&2, Qs.Kv()>
  for query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  for +twice: {I.twice(needed, headers) == True{} : Bool}
  {Defs.run(
      T.Needing(A, T.Needs{needed, missing, others, find}, status, path, inputs,
        answer),
      T.route_for(A, T.Needs{needed, missing, others, find}, verb, path, id,
        says, inputs, status, answer, handler),
      R.Asked{parts, query, headers, body})
    == T.unread(missing) : IO(R.Said)}

# LAW: a header input that two of the request's headers are for, wherever they
# and it are and in whatever letters, is a header that came twice
law twice_seen:
  for +before: List<&2, I.Input>
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +shape: S.Shape
  for +after: List<&2, I.Input>
  for +first: List<&2, Http.Header>
  for +one: String
  for +value: String
  for +between: List<&2, Http.Header>
  for +two: String
  for +other: String
  for +last: List<&2, Http.Header>
  for +is_one: {String.eq(String.to_lower(one), String.to_lower(name)) == True{}
    : Bool}
  for +is_two: {String.eq(String.to_lower(two), String.to_lower(name)) == True{}
    : Bool}
  {I.twice(List.append(&2, I.Input, before,
      I.Input{I.Header{}, S.Field{name, says, presence, shape}} <> after),
    List.append(&2, Http.Header, first, Http.H{one, value}
      <> List.append(&2, Http.Header, between, Http.H{two, other} <> last)))
    == True{} : Bool}

# LAW: inputs of the need that don't all fit, a missing one too, are refused the
# same way
law unfit_refused:
  for -A: Data
  for +needed: List<&2, I.Input>
  for +missing: Declared.Refusal()
  for +others: List<&2, Declared.Refusal()>
  for find: I.Takes(needed, IO(T.Reply<A>))
  for verb: String
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for handler: @+value: A -> I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  for parts: List<&2, Qs.Kv()>
  for query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  for +errors: List<&2, Value.Json>
  for +wrong: {I.given(needed, parts, query, headers, Bytes.from_string(""))
    == Check.Wrong{errors} : Check.Read<I.Given(needed)>}
  {Defs.run(
      T.Needing(A, T.Needs{needed, missing, others, find}, status, path, inputs,
        answer),
      T.route_for(A, T.Needs{needed, missing, others, find}, verb, path, id,
        says, inputs, status, answer, handler),
      R.Asked{parts, query, headers, body})
    == T.unread(missing) : IO(R.Said)}

# LAW: that refusal is the need's status and reason
law missing_said:
  for status: U32
  for why: String
  {T.unread((status, why))
    == IO.pure(R.Said, R.Refused{status, Json.str(why)}) : IO(R.Said)}

# LAW: otherwise `find` gets the values that were read; the value it gives goes
# to the handler, on the request as it was, body and all
law found_read:
  for -A: Data
  for +needed: List<&2, I.Input>
  for +missing: Declared.Refusal()
  for +others: List<&2, Declared.Refusal()>
  for find: I.Takes(needed, IO(T.Reply<A>))
  for verb: String
  for +path: String
  for id: String
  for says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for handler: @+value: A -> I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  for parts: List<&2, Qs.Kv()>
  for query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  for +values: I.Given(needed)
  for +once: {I.twice(needed, headers) == False{} : Bool}
  for +good: {I.given(needed, parts, query, headers, Bytes.from_string(""))
    == Check.Good{values} : Check.Read<I.Given(needed)>}
  {Defs.run(
      T.Needing(A, T.Needs{needed, missing, others, find}, status, path, inputs,
        answer),
      T.route_for(A, T.Needs{needed, missing, others, find}, verb, path, id,
        says, inputs, status, answer, handler),
      R.Asked{parts, query, headers, body})
    == IO.bind(T.Reply<A>, R.Said,
      I.run(needed, IO(T.Reply<A>), find, values),
      got => T.found(A, got, Nil{}, value => T.on(inputs, status, answer,
        handler(value), R.Asked{parts, query, headers, body})))
    : IO(R.Said)}

# LAW: a refusal of `find` is the answer, whatever would have come next
law refusal_stops:
  for -A: Data
  for status: U32
  for why: String
  for headers: List<&2, Headers.Field()>
  for next: A -> IO(R.Said)
  {T.found(A, T.No{status, why}, headers, next)
    == IO.pure(R.Said, R.Turned{headers, status, Json.str(why)})
    : IO(R.Said)}

# LAW: so are the problems `find` refuses with
law problems_stop:
  for -A: Data
  for status: U32
  for problems: List<&2, T.Problem>
  for headers: List<&2, Headers.Field()>
  for next: A -> IO(R.Said)
  {T.found(A, T.Wrong{status, problems}, headers, next)
    == IO.pure(R.Said, R.Turned{headers, status,
      Json.arr_of(~T.Problem, ~T.entry, problems)}) : IO(R.Said)}

# LAW: a value of `find` is what comes next is given
law value_goes_on:
  for -A: Data
  for value: A
  for headers: List<&2, Headers.Field()>
  for next: A -> IO(R.Said)
  {T.found(A, T.Ok{value}, headers, next) == next(value) : IO(R.Said)}

# LAW: headers put on what `find` said are kept for its refusal
law headers_kept:
  for -A: Data
  for more: List<&2, Headers.Field()>
  for reply: T.Reply<A>
  for headers: List<&2, Headers.Field()>
  for next: A -> IO(R.Said)
  {T.found(A, T.Headed{more, reply}, headers, next)
    == T.found(A, reply, List.append(&2, Headers.Field(), headers, more), next)
    : IO(R.Said)}

# LAW: a route that compiles has its own inputs declared right without the
# need, the need's declared right alone, and none of the need's in the body
law sound_need:
  for +needed: List<&2, I.Input>
  for +refused: List<&2, Declared.Refusal()>
  for +status: U32
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {T.unfit(needed, refused, status, path, inputs, answer) == None{}
    : Maybe<&2, String>}
  ({Declared.refused(status, path, inputs, answer) == None{}
      : Maybe<&2, String>}
    & {I.body.any(needed) == False{} : Bool}
    & {Declared.trouble("/", needed, E.record([])) == None{}
      : Maybe<&2, String>})

# LAW: with the app's shape for errors, the refusal for a need that isn't there
# is sent in it, under the need's status
law missing_shaped:
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +status: U32
  for +why: String
  {IO.bind(R.Said, Http.Reply, T.unread((status, why)),
      said => IO.pure(Http.Reply, T.shown(shape, told, said)))
    == IO.pure(Http.Reply, T.refusal(Declared.is_status(status), shape, told,
      Nil{}, status, Json.str(why))) : IO(Http.Reply)}

# LAW: and a refusal of `find`, with its headers
law refused_shaped:
  for -A: Data
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +status: U32
  for +why: String
  for +headers: List<&2, Headers.Field()>
  for next: A -> IO(R.Said)
  {IO.bind(R.Said, Http.Reply, T.found(A, T.No{status, why}, headers, next),
      said => IO.pure(Http.Reply, T.shown(shape, told, said)))
    == IO.pure(Http.Reply, T.refusal(Bool.and(Declared.is_status(status),
      Headers.sound(headers)), shape, told, headers, status, Json.str(why)))
    : IO(Http.Reply)}
