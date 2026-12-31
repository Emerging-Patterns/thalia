# Only a GET or a HEAD of the page's path is answered by the plugin. A request
# with another method, one for another path, the query aside, and one that
# couldn't be read all go on to what answers, which is asked once, and its
# reply is handed on as it is: as if the plugin weren't there.
import Base
import ezhttp@0.54.0.0/src/http.bend as Http
import ezhttp@0.54.0.0/src/qs.bend as Qs
import ../main.bend as Docs

# LAW: a method other than GET and HEAD goes on, whatever the path
law other_methods_go_on:
  for +path: String
  for shown: Unit -> Http.Reply
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +sent: String
  for answer: Unit -> IO(Http.Reply)
  for +not_get: {String.eq(method, "GET") == False{} : Bool}
  for +not_head: {String.eq(method, "HEAD") == False{} : Bool}
  {Docs.serving(path, shown)(Http.Request{method, target, headers, sent})(answer)
    == answer(Unit{}) : IO(Http.Reply)}

# LAW: another path goes on, whatever the method
law other_paths_go_on:
  for +path: String
  for shown: Unit -> Http.Reply
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +sent: String
  for answer: Unit -> IO(Http.Reply)
  for +other: {String.eq(Qs.target.path(target), path) == False{} : Bool}
  {Docs.serving(path, shown)(Http.Request{method, target, headers, sent})(answer)
    == answer(Unit{}) : IO(Http.Reply)}

# LAW: a request that couldn't be read goes on
law unread_goes_on:
  for +path: String
  for shown: Unit -> Http.Reply
  for +why: String
  for answer: Unit -> IO(Http.Reply)
  {Docs.serving(path, shown)(Http.Bad{why})(answer) == answer(Unit{}) : IO(Http.Reply)}
