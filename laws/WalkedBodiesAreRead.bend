# A body that all of a route's inputs are in is mostly read straight from its
# octets, with no JSON value made. That changes nothing of what a handler is
# given or a client told: it is what reading the body as a value first gives.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.48.0.0/src/http.bend as Http
import ezhttp@0.48.0.0/src/qs.bend as Qs
import 0x543a8e04acb15acf46b0628ce1e80576/src/check.bend as Check
import ../src/input.bend as I

# LAW: the values of a route's inputs are those of its body read as a value first
law given_as_read:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for octets: Bytes.Bytes
  {I.given(inputs, path, query, headers, octets) == I.given.tree(inputs, path, query, headers, octets)
    : Check.Read<I.Given(inputs)>}
