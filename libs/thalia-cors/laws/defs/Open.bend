# whether a reply allows no cookies and names no origin but `*`
import Base
import ezhttp@0.54.0.0/src/http.bend as Http

# whether a header is one such a reply may have: `credit` says that it allows
# cookies, `origin` that it names an origin and `star` that this is `*`
def may(credit: Bool, origin: Bool, star: Bool) -> Bool:
  Bool.and(Bool.not(credit), Bool.or(Bool.not(origin), star))

# whether all of the headers may be there, their names in any letters
def all(headers: List<&2, Http.Header>) -> Bool:
  match headers:
    case Nil{}:
      True{}
    case Con{Http.H{+name, value}, more}:
      Bool.and(may(
        String.eq("access-control-allow-credentials", String.to_lower(name)),
        String.eq("access-control-allow-origin", String.to_lower(name)),
        String.eq(value, "*")), all(more))

# the same of a reply; a torn one is never sent as it is
def open(reply: Http.Reply) -> Bool:
  match reply:
    case Http.Torn{_}:
      True{}
    case Http.Reply{_, headers, _}:
      all(headers)
