# The cookies of a request: the `name=value` pairs of its `Cookie` headers.
import Base
import ezhttp@0.54.0.0/src/http.bend as Http
import ezhttp@0.54.0.0/src/qs.bend as Qs

# a pair with a character more at the start of its name
def longer(char: Char, got: Maybe<&2, Qs.Kv()>) -> Maybe<&2, Qs.Kv()>:
  match got:
    case None{}:
      None{}
    case Some{(name, value)}:
      Some{(SCon{char, name}, value)}

# the rest of a piece, after the character this one starts with: a `=` ends the
# name
def cut.on(
  is_equals: Bool,
  char: Char,
  rest: String,
  later: Maybe<&2, Qs.Kv()>
) -> Maybe<&2, Qs.Kv()>:
  match is_equals:
    case True{}:
      Some{("", rest)}
    case False{}:
      longer(char, later)

# a piece at its first `=`: what is before it and what is after, none when it
# has no `=`
def cut(piece: String) -> Maybe<&2, Qs.Kv()>:
  match piece:
    case SNil{}:
      None{}
    case SCon{+char, +more}:
      cut.on(Char.is_eq(char, '='), char, more, cut(more))

# the cookie of a piece, before those after it
def added(got: Maybe<&2, Qs.Kv()>, rest: List<&2, Qs.Kv()>) -> List<&2, Qs.Kv()>:
  match got:
    case None{}:
      rest
    case Some{(name, value)}:
      (String.trim(name), String.trim(value)) <> rest

# the cookies of the pieces of a value
def pieces(texts: List<&2, String>) -> List<&2, Qs.Kv()>:
  match texts:
    case Nil{}:
      Nil{}
    case Con{piece, more}:
      added(cut(piece), pieces(more))

# the cookies of one header's value
def pairs(value: String) -> List<&2, Qs.Kv()>:
  pieces(String.split(value, ';'))

# one header's before the rest, when it is a `Cookie` header
def from(
  is_cookie: Bool,
  value: String,
  rest: List<&2, Qs.Kv()>
) -> List<&2, Qs.Kv()>:
  match is_cookie:
    case True{}:
      List.append(&2, Qs.Kv(), pairs(value), rest)
    case False{}:
      rest

# the cookies of all the headers, in their order
def cookies(headers: List<&2, Http.Header>) -> List<&2, Qs.Kv()>:
  match headers:
    case Nil{}:
      Nil{}
    case Con{Http.H{name, value}, more}:
      from(String.eq(String.to_lower(name), "cookie"), value, cookies(more))
