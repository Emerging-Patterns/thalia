# A GET or a HEAD of the page's path is answered with the page, and nothing else
# is asked. The page is made before there is a request: it takes none, so
# whatever the request's headers, body, query and the rest of its target are,
# the reply is the same, and nothing a sender wrote gets into it. (A HEAD gets
# the same reply, whose body ezhttp's server leaves out.)
#
# The laws are of every page that could be shown. `page(path)` is `serving` of
# the page of that path, which is made of the path and the text of
# page/page.html alone. What that page's headers and script are is not said
# here: tests/smoke.sh and tests/page.sh hold those.
import Base
import ezhttp@0.49.0.0/src/http.bend as Http
import ezhttp@0.49.0.0/src/qs.bend as Qs
import ../main.bend as Docs

# LAW: a GET of the path gets the path's page
law a_get_gets_the_page:
  for +path: String
  for shown: Unit -> Http.Reply
  for +target: String
  for +headers: List<&2, Http.Header>
  for +sent: String
  for answer: Unit -> IO(Http.Reply)
  for +here: {String.eq(Qs.target.path(target), path) == True{} : Bool}
  {Docs.serving(path, shown)(Http.Request{"GET", target, headers, sent})(answer)
    == IO.pure(Http.Reply, shown(Unit{})) : IO(Http.Reply)}

# LAW: and so does a HEAD
law a_head_gets_the_page:
  for +path: String
  for shown: Unit -> Http.Reply
  for +target: String
  for +headers: List<&2, Http.Header>
  for +sent: String
  for answer: Unit -> IO(Http.Reply)
  for +here: {String.eq(Qs.target.path(target), path) == True{} : Bool}
  {Docs.serving(path, shown)(Http.Request{"HEAD", target, headers, sent})(answer)
    == IO.pure(Http.Reply, shown(Unit{})) : IO(Http.Reply)}
