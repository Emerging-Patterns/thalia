# The cookies a request brings are the `name=value` pairs of its `Cookie`
# headers (RFC 6265 §4.2 and §5.4), the header's name in any letters; no other
# header is read for them, and several `Cookie` headers are one list, in their
# order (as RFC 9113 §8.2.3 joins them). A header's value is cut at each `;`.
# Of a piece, what comes before its first `=` is the name and all that comes
# after it the value, both without the blanks around them; a piece with no `=`
# is no cookie. Nothing else is done to either: quotes around a value stay, as a
# browser keeps them and sends them back, and nothing is percent-decoded.
# Starlette, and so FastAPI, takes the quotes off.
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ./defs/Cookies.bend as Defs
import ../src/cookies.bend as C

# LAW: a `;` cuts a value in two, whose cookies are those of the one and then
# those of the other
law cut_at_semicolons:
  for +one: String
  for +two: String
  {C.pairs(one ++ ";" ++ two)
    == List.append(&2, Qs.Kv(), C.pairs(one), C.pairs(two))
    : List<&2, Qs.Kv()>}

# LAW: a piece with a `=` is a cookie: the name up to the first one, the value
# all after it, without the blanks around them
law named_piece:
  for +name: String
  for +value: String
  for +plain: {Defs.free(name, ';') == True{} : Bool}
  for +first: {Defs.free(name, '=') == True{} : Bool}
  for +one: {Defs.free(value, ';') == True{} : Bool}
  {C.pairs(name ++ "=" ++ value) == [(String.trim(name), String.trim(value))]
    : List<&2, Qs.Kv()>}

# LAW: one without is none
law unnamed_piece:
  for +piece: String
  for +plain: {Defs.free(piece, ';') == True{} : Bool}
  for +bare: {Defs.free(piece, '=') == True{} : Bool}
  {C.pairs(piece) == Nil{} : List<&2, Qs.Kv()>}

# LAW: the cookies of headers are those of each `Cookie` header's value, one
# after the other, and of no other header
law of_each_header:
  for +name: String
  for +value: String
  for +more: List<&2, Http.Header>
  {C.cookies(Http.H{name, value} <> more)
    == Bool.pick(List<&2, Qs.Kv()>, String.eq(String.to_lower(name), "cookie"),
      List.append(&2, Qs.Kv(), C.pairs(value), C.cookies(more)),
      C.cookies(more))
    : List<&2, Qs.Kv()>}
