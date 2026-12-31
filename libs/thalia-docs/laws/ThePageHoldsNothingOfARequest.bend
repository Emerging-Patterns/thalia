# A GET or a HEAD of the page's path is answered with the page, and nothing else
# is asked. The reply is made before there is a request: it takes none, so
# whatever the request's headers, body, query and the rest of its target are,
# the reply is the same, and nothing a sender wrote gets into it. (A HEAD gets
# the same reply, whose body ezhttp's server leaves out.)
#
# The reply of `scalar.from` is made of the folder and the path it was given and
# nothing else, and so is that of `swagger.from`; `scalar` and `swagger` are
# those of the folders of src/pins.bend. What the headers and the page say is
# not said here: tests/smoke.sh holds that.
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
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

# LAW: Scalar's plugin answers a GET of its path with a reply of the folder and the
# path alone
law scalar_gets_only_its_page:
  for +path: String
  for +folder: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +sent: String
  for answer: Unit -> IO(Http.Reply)
  for +here: {String.eq(Qs.target.path(target), path) == True{} : Bool}
  {Docs.scalar.from(path, folder)(Http.Request{"GET", target, headers, sent})(answer)
    == IO.pure(Http.Reply, Docs.scalar.reply(folder, path)) : IO(Http.Reply)}

# LAW: Swagger UI's plugin answers a GET of its path with a reply of the folder and the
# path alone
law swagger_gets_only_its_page:
  for +path: String
  for +folder: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +sent: String
  for answer: Unit -> IO(Http.Reply)
  for +here: {String.eq(Qs.target.path(target), path) == True{} : Bool}
  {Docs.swagger.from(path, folder)(Http.Request{"GET", target, headers, sent})(answer)
    == IO.pure(Http.Reply, Docs.swagger.reply(folder, path)) : IO(Http.Reply)}
