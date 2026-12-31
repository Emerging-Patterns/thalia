# Plugins go around the answering of a request, in the order they are listed:
# the first sees the request first and the reply last. What a plugin is handed
# is what the ones after it and the routes answer, so one that answers in its
# place keeps the handler from running, and without plugins a request is
# answered as `serve` does (laws/FirstRouteAnswers.bend). Each is asked with the
# method, the target and the headers as they came, and an empty body.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.60.0.0/src/http.bend as Http
import ../main.bend as T
import ../src/plugin.bend as P
import ../src/route.bend as R

# LAW: with none it is what `serve` answers
law none_changes_nothing:
  for title: String
  for version: String
  for routes: List<&1, R.Route<R.Sound{}>>
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  {T.serve_with(Nil{}, title, version, routes, method, target, headers, body)
    == R.serve(title, version, routes, method, target, headers, body)
    : IO(Http.Reply)}

# LAW: the first is given the request, and what the others make of it
law first_outermost:
  for plugin: P.Plugin()
  for more: List<&1, P.Plugin()>
  for title: String
  for version: String
  for routes: List<&1, R.Route<R.Sound{}>>
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  {T.serve_with(plugin <> more, title, version, routes, method, target, headers,
    body) == plugin(Http.Request{method, target, headers, ""})(_u =>
      T.serve_with(more, title, version, routes, method, target, headers, body))
    : IO(Http.Reply)}

# LAW: one that answers itself is all that happens
law answers_instead:
  for reply: Http.Reply
  for more: List<&1, P.Plugin()>
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  {P.around((_a => _n => IO.pure(Http.Reply, reply)) <> more, asked, answer)
    == IO.pure(Http.Reply, reply) : IO(Http.Reply)}
