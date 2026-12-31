# A request for a path that is known under other methods only is told which:
# 405 comes with `allow`, as RFC 9110 §15.5.6 has it ("The origin server MUST
# generate an Allow header field in a 405 response"). It names exactly the
# methods of the routes that have the path, each once, and HEAD where there is
# GET, since that is answered as one (laws/HeadIsAnsweredAsGet.bend). The
# document's path is known under GET and HEAD.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.14.0.0/main.bend as Json
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/declared.bend as Shapes
import ./defs/Finding.bend as Defs
import ../src/route.bend as R

# LAW: a method is noted for a path when a route has both, or it was before
law known_exactly:
  for routes: List<&1, R.Route<R.Sound{}>>
  for +parts: List<&2, String>
  for +seen: List<&2, String>
  for +method: String
  {Shapes.has(method, Defs.known_as(routes, parts, seen))
    == Bool.or(Shapes.has(method, seen),
      Defs.any_answers(routes, method, parts)) : Bool}

# LAW: a path known under these methods is 405 and names them
law others_told:
  for +verb: String
  for +more: List<&2, String>
  for query: List<&2, Qs.Kv()>
  for headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  {R.answer(R.Elsewhere{verb <> more}, query, headers, body) == IO.pure(Http.Reply,
    Http.Reply{405,
      [Http.H{"allow", String.join(R.allowed(verb <> more), ", ")},
        Http.H{"content-type", "application/json"}],
      Json.print(R.detail(Json.str("Method Not Allowed")))}) : IO(Http.Reply)}

# LAW: a method is named exactly when it is one of them, or HEAD and GET is
law named_exactly:
  for +verbs: List<&2, String>
  for +method: String
  {Shapes.has(method, R.allowed(verbs))
    == Bool.or(Bool.and(Shapes.has("GET", verbs), String.eq(method, "HEAD")),
      Shapes.has(method, verbs)) : Bool}

# LAW: and once
law named_once:
  for +verbs: List<&2, String>
  {Shapes.distinct(R.allowed(verbs)) == True{} : Bool}
