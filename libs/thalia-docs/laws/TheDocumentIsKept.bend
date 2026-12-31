# `document(made)` answers a GET or a HEAD of /openapi.json, whatever its query,
# with `made`, and nothing else is asked. (A HEAD gets the same reply, whose
# body ezhttp's server leaves out, as thalia does of its own.) Every other
# method and path goes on to what answers, which is asked once. Only a 200 is
# kept: with another status, or a torn reply, every request goes on, the
# document's too, so that a `prepared` that was refused is not the answer for
# good. And when `made` is what the app would answer a request with, the answer
# to it is that of the app, whatever the request is.
#
# `prepared` and `prepared.errors` ask the app's serve call for that document,
# with no headers and no body.
#
# Trusted, not proved: that the app answers a GET of the document the same way
# every time, whatever its headers. What it says of a request's headers, such as
# a plugin's in `prepared`'s list, is said once. thalia's own document depends
# on the title, the version and the routes alone. Which plugin is listed before
# which is the app's: tests/kept.sh holds that one behind thalia-auth asks for
# the token.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ../main.bend as Docs

# LAW: a GET of the document gets the one that was made
law a_get_gets_the_document:
  for +headers: List<&2, Http.Header>
  for +text: String
  for +target: String
  for +asked: List<&2, Http.Header>
  for +sent: String
  for answer: Unit -> IO(Http.Reply)
  for +here: {String.eq(Qs.target.path(target), "/openapi.json") == True{} : Bool}
  {Docs.document(Http.Reply{200, headers, text})(
      Http.Request{"GET", target, asked, sent})(answer)
    == IO.pure(Http.Reply, Http.Reply{200, headers, text}) : IO(Http.Reply)}

# LAW: and so does a HEAD
law a_head_gets_the_document:
  for +headers: List<&2, Http.Header>
  for +text: String
  for +target: String
  for +asked: List<&2, Http.Header>
  for +sent: String
  for answer: Unit -> IO(Http.Reply)
  for +here: {String.eq(Qs.target.path(target), "/openapi.json") == True{} : Bool}
  {Docs.document(Http.Reply{200, headers, text})(
      Http.Request{"HEAD", target, asked, sent})(answer)
    == IO.pure(Http.Reply, Http.Reply{200, headers, text}) : IO(Http.Reply)}

# LAW: a method other than GET and HEAD goes on
law other_methods_reach_the_app:
  for +made: Http.Reply
  for +method: String
  for +target: String
  for +asked: List<&2, Http.Header>
  for +sent: String
  for answer: Unit -> IO(Http.Reply)
  for +not_get: {String.eq(method, "GET") == False{} : Bool}
  for +not_head: {String.eq(method, "HEAD") == False{} : Bool}
  {Docs.document(made)(Http.Request{method, target, asked, sent})(answer)
    == answer(Unit{}) : IO(Http.Reply)}

# LAW: another path goes on
law other_paths_reach_the_app:
  for +made: Http.Reply
  for +method: String
  for +target: String
  for +asked: List<&2, Http.Header>
  for +sent: String
  for answer: Unit -> IO(Http.Reply)
  for +other: {String.eq(Qs.target.path(target), "/openapi.json") == False{} : Bool}
  {Docs.document(made)(Http.Request{method, target, asked, sent})(answer)
    == answer(Unit{}) : IO(Http.Reply)}

# LAW: a reply that isn't a 200 is not kept
law only_a_200_is_kept:
  for +status: U32
  for +headers: List<&2, Http.Header>
  for +text: String
  for +request: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +not_ok: {U32.is_eq(status, 200) == False{} : Bool}
  {Docs.document(Http.Reply{status, headers, text})(request)(answer)
    == answer(Unit{}) : IO(Http.Reply)}

# LAW: nor is a torn one
law a_torn_reply_is_not_kept:
  for +why: String
  for +request: Http.Request
  for answer: Unit -> IO(Http.Reply)
  {Docs.document(Http.Torn{why})(request)(answer) == answer(Unit{}) : IO(Http.Reply)}

# LAW: when the app would answer with what was made, the answer is the app's
law the_answer_is_the_apps:
  for +made: Http.Reply
  for +request: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +same: {answer(Unit{}) == IO.pure(Http.Reply, made) : IO(Http.Reply)}
  {Docs.document(made)(request)(answer) == answer(Unit{}) : IO(Http.Reply)}

# LAW: what is prepared is the app's answer to a GET of the document
law prepared_asks_for_the_document:
  for serve: @+method: String -> @+target: String
    -> @+headers: List<&2, Http.Header> -> Bytes.Bytes -> IO(Http.Reply)
  {Docs.prepared(serve) == serve("GET", "/openapi.json", Nil{}, Bytes.new(0))
    : IO(Http.Reply)}

# LAW: and so for a serve call with errors of its own
law prepared_errors_asks_for_the_document:
  for serve: String -> String -> List<&2, Http.Header> -> Bytes.Bytes
    -> IO(Http.Reply)
  {Docs.prepared.errors(serve)
    == serve("GET", "/openapi.json", Nil{}, Bytes.new(0)) : IO(Http.Reply)}
