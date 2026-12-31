# HEAD is answered as GET, status and headers and all: RFC 9110 §9.3.2, "The
# HEAD method is identical to GET except that the server MUST NOT send content
# in the response". The server leaves the body out.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/http.bend as Http
import ../src/route.bend as R

# LAW: a HEAD is the same request as a GET
law head_as_get:
  for title: String
  for version: String
  for routes: List<&1, R.Route<R.Sound{}>>
  for +target: String
  for headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  {R.serve(title, version, routes, "HEAD", target, headers, body)
    == R.serve(title, version, routes, "GET", target, headers, body)
    : IO(Http.Reply)}

# LAW: any other method is itself
law other_itself:
  for +method: String
  for +other: {String.eq(method, "HEAD") == False{} : Bool}
  {R.verb(method) == method : String}
