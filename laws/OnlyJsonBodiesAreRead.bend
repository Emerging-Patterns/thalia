# A route that takes a body reads it only when the request says it is JSON: a
# Content-Type of `application/json` or `application/<anything>+json`, in any
# letters, with or without parameters (RFC 9110 §8.3.1). With none, with
# another, or with several that don't name one type, the answer is 415: nothing
# of the body is read and the handler doesn't run. A browser asks before it
# lets a page of another site send such a type, so no page can change anything
# in an API without that being allowed. An empty body is as it was, and a route
# that takes none doesn't look. A request of such a type is never answered 415
# for it: what it gets is what its inputs give (HandlersGetOnlyWhatFits.on_read,
# for every request that is not refused here).
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.60.0.0/src/http.bend as Http
import ezhttp@0.60.0.0/src/qs.bend as Qs
import ezjson@1.14.0.0/main.bend as Json
import 0xc5e55043351cdf0f8efa120da1a9b207/src/shape.bend as S
import ./defs/Media.bend as Defs
import ../main.bend as T
import ../src/input.bend as I
import ../src/route.bend as R

# LAW: a request that is to be refused is answered 415, whatever the handler
law refused:
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for handler: I.Takes(inputs, IO(T.Reply<S.Of(answer)>))
  for path: List<&2, Qs.Kv()>
  for query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +len: U32
  for words: Array<U32>
  for +bad: {Defs.refused(inputs, len, headers) == True{} : Bool}
  {T.on(inputs, status, answer, handler,
      R.Asked{path, query, headers, Bytes.Bytes{len, words}})
    == IO.pure(R.Said, R.Said{415, R.detail(Json.str(
      "Send the body with Content-Type: application/json"))}) : IO(R.Said)}

# LAW: with one Content-Type field it is its media type that counts
law one_field:
  for +value: String
  {Defs.labelled([Http.H{"content-type", value}])
    == Defs.is_json(Defs.essence(value)) : Bool}

# LAW: whose parameters change nothing
law parameters_ignored:
  for +value: String
  for +parameters: String
  {Defs.essence(value ++ ";" ++ parameters) == Defs.essence(value) : String}

# LAW: with no such field a body isn't taken for JSON
law none_refused:
  for +headers: List<&2, Http.Header>
  for +none: {Defs.types(headers) == Nil{} : List<&2, String>}
  {Defs.labelled(headers) == False{} : Bool}
