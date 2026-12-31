# The headers of the protocol are the plugin's to say: `Access-Control-Allow-
# Origin`, `-Allow-Credentials`, `-Expose-Headers`, `-Allow-Methods`,
# `-Allow-Headers` and `-Max-Age`, in any letters. One that a reply already
# has, from a handler or from another plugin, is taken off, for an origin that
# is allowed and for one that isn't, so that a browser never gets two of them
# and no reply opens what the `cfg` refuses. What goes out is what the rules
# give the request, each name once, and after it every other header of the
# reply, as it was and in its order. It holds for the replies `adorn` is given
# too, which is the same function. A preflight is answered by the rules alone,
# so there is nothing to take off.
#
# also rests on: laws/OwnRepliesCarryTheRules.bend (which headers the rules give)
import Base
import ezhttp@0.62.0.0/src/cors.bend as Rules
import ezhttp@0.62.0.0/src/http.bend as Http
import ./defs/Owned.bend as Owned
import ../main.bend as Cors

# a reply with these headers after its own
def followed(reply: Http.Reply, rest: List<&2, Http.Header>) -> Http.Reply:
  match reply:
    case Http.Torn{why}:
      Http.Torn{why}
    case Http.Reply{status, headers, body}:
      Http.Reply{status, List.append(&2, Http.Header, headers, rest), body}

# whether no header has this name, in any letters
def absent(+name: String, headers: List<&2, Http.Header>) -> Bool:
  match headers:
    case Nil{}:
      True{}
    case Con{Http.H{other, _}, more}:
      Bool.and(Bool.not(String.eq(String.to_lower(other), name)),
        absent(name, more))

# whether no name comes twice, in any letters
def once(headers: List<&2, Http.Header>) -> Bool:
  match headers:
    case Nil{}:
      True{}
    case Con{Http.H{name, _}, +more}:
      Bool.and(absent(String.to_lower(name), more), once(more))

# whether a reply names no header twice
def each_once(reply: Http.Reply) -> Bool:
  match reply:
    case Http.Torn{_}:
      True{}
    case Http.Reply{_, headers, _}:
      once(headers)

# LAW: a reply goes out with what it would get with no header of its own, and
# after that its headers that are not the plugin's
law theirs_taken_off:
  for +cfg: Rules.Cfg
  for +verb: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +sent: String
  for +status: U32
  for +had: List<&2, Http.Header>
  for +body: String
  {Cors.replied(cfg, Http.Request{verb, target, headers, sent},
      Http.Reply{status, had, body})
    == followed(Cors.replied(cfg, Http.Request{verb, target, headers, sent},
      Http.Reply{status, [], body}), Owned.others(had))
    : Http.Reply}

# LAW: what the plugin adds names each header once
law own_once:
  for +cfg: Rules.Cfg
  for +verb: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +sent: String
  for +status: U32
  for +body: String
  {each_once(Cors.replied(cfg, Http.Request{verb, target, headers, sent},
      Http.Reply{status, [], body})) == True{} : Bool}
