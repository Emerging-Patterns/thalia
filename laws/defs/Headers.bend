# What a header of a handler's is, as the laws of headers say it.
import Base
import ezhttp@0.54.0.0/src/http.bend as Http
import ezhttp@0.54.0.0/src/safe.bend as Safe
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc5e55043351cdf0f8efa120da1a9b207/src/number.bend as N
import 0xc5e55043351cdf0f8efa120da1a9b207/src/object.bend as Object
import ./Refusals.bend as Refusals
import ../../main.bend as T
import ../../src/route.bend as R

# a header of an answer: its name and its value
def Field() -> Data:
  Sigma<&2, &2, String, _ => String>

# the names that are thalia's or the server's, or speak of the connection
def owned() -> List<&2, String>:
  ["content-type", "content-length", "transfer-encoding", "connection",
    "keep-alive", "upgrade", "te", "trailer"]

# whether a text is one of these
def among(+one: String, texts: List<&2, String>) -> Bool:
  match texts:
    case Nil{}:
      False{}
    case Con{text, more}:
      Bool.or(String.eq(one, text), among(one, more))

# whether a character may stand in a value: a tab, or no control character
def shown(+cp: U32) -> Bool:
  Bool.not(Bool.or(Bool.and(U32.is_lt(cp, 32), Bool.not(U32.is_eq(cp, 9))),
    U32.is_eq(cp, 127)))

# whether every character of a value may
def value(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{Chr{+cp}, more}:
      Bool.and(shown(cp), value(more))

# whether a header may be sent: its name a token (RFC 9110 §5.6.2) that is
# nobody else's, in any letters, and its value free of control characters
def may(+name: String, text: String) -> Bool:
  Bool.and(Safe.token(name),
    Bool.and(Bool.not(among(String.to_lower(name), owned())), value(text)))

# whether each of these may
def all(fields: List<&2, Field()>) -> Bool:
  match fields:
    case Nil{}:
      True{}
    case Con{(name, text), more}:
      Bool.and(may(name, text), all(more))

# these headers as a reply holds them, each as given and in their order
def lines(fields: List<&2, Field()>) -> List<&2, Http.Header>:
  match fields:
    case Nil{}:
      Nil{}
    case Con{(name, text), more}:
      Http.H{name, text} <> lines(more)

# a reply with these after its own headers
def adorned(reply: Http.Reply, fields: List<&2, Field()>) -> Http.Reply:
  match reply:
    case Http.Reply{status, own, body}:
      Http.Reply{status, List.append(&2, Http.Header, own, lines(fields)), body}
    case Http.Torn{why}:
      Http.Torn{why}

# whether a status is that of an answer: 200 to 599
def status(+code: U32) -> Bool:
  Bool.and(U32.is_ge(code, 200), U32.is_lt(code, 600))

# a header a route says an answer has: under which status, its name and what is
# said of it
def Sent() -> Data:
  Sigma<&2, &2, U32, _ => Sigma<&2, &2, String, _ => String>>

# a status and a name, alike in any letters
def key(code: U32, name: String) -> String:
  U32.show(code) ++ " " ++ String.to_lower(name)

# whether declarations are right beside those seen: each status that of an
# answer, each name one that a handler may set, and none twice under a status
def declared(sends: List<&2, Sent()>, +seen: List<&2, String>) -> Bool:
  match sends:
    case Nil{}:
      True{}
    case Con{(+code, (+name, _)), more}:
      Bool.and(status(code), Bool.and(may(name, ""),
        Bool.and(Bool.not(among(key(code, name), seen)),
          declared(more, key(code, name) <> seen))))

# whether there is no trouble
def fine(trouble: Maybe<&2, String>) -> Bool:
  match trouble:
    case None{}:
      True{}
    case Some{_}:
      False{}

# what the document says of one header
def told(says: String) -> Value.Json:
  Json.obj([("description", Json.str(says)),
    ("schema", Json.obj([("type", Json.str("string"))]))])

# one declaration before the rest, when it is of this status
def mine(
  here: Bool,
  name: String,
  says: String,
  rest: List<&2, Object.Member()>
) -> List<&2, Object.Member()>:
  match here:
    case True{}:
      (name, told(says)) <> rest
    case False{}:
      rest

# the headers declared under a status
def under(
  sends: List<&2, Sent()>,
  +code: String
) -> List<&2, Object.Member()>:
  match sends:
    case Nil{}:
      Nil{}
    case Con{(at, (name, says)), more}:
      mine(String.eq(N.digits(at), code), name, says, under(more, code))

# an answer without its status
def answer(member: Object.Member()) -> Value.Json:
  (_, json) = member
  json

# the route there is when there is no trouble with its headers
def taken(
  trouble: Maybe<&2, String>,
  route: T.Sending(trouble),
  none: {trouble == None{} : Maybe<&2, String>}
) -> R.Route:
  match trouble:
    case None{}:
      route
    case Some{why}:
      Empty.absurd(R.Route, Refusals.impossible(why, none))
