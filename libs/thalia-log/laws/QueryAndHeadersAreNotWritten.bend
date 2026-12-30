# The query string and the headers of a request, which can hold secrets, are not
# written, and neither is its body: the line of a request with them is that of
# the request without them. The line is the method, the path up to the first
# `?`, the status and the milliseconds, and nothing else of the request. The
# path itself is written, so a secret in it is too.
import Base
import ezhttp@0.46.0.0/src/http.bend as Http
import ../src/line.bend as Line

# LAW: what follows a `?`, the headers and the body change nothing
law only_method_and_path:
  for +method: String
  for +path: String
  for +query: String
  for +headers: List<&2, Http.Header>
  for +body: String
  for +status: U32
  for +ms: Nat
  {Line.line(Http.Request{method, path ++ SCon{'?', query}, headers, body},
      status, ms)
    == Line.line(Http.Request{method, path, [], ""}, status, ms) : String}
