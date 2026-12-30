# What is sent for an answer, be it a route's or a handler's refusal, is what
# its status allows. A 204, a 205 and a 304 are sent with no body and no
# `content-type`. Any other status from 200 to 599 is sent as it is, with the
# answer in JSON. No other status is sent: after a 1xx a client waits for
# another reply, and HTTP has no others, so such an answer is sent as 500, its
# body unchanged.
#
# A route's own status is seen to by the compiler (WrongRoutesDoNotCompile); a
# handler's refusal is only known when it is made. What a plugin answers is not
# looked at.
import Base
import ezhttp@0.48.0.0/src/http.bend as Http
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ./defs/Statuses.bend as Defs
import ../src/route.bend as R

# LAW: a status with a body is sent with the answer
law body_sent:
  for +status: U32
  for +body: Value.Json
  for +final: {Defs.is_final(status) == True{} : Bool}
  for +has: {Defs.is_bodiless(status) == False{} : Bool}
  {R.reply(R.Said{status, body}) == Http.Reply{status,
    [Http.H{"content-type", "application/json"}], Json.print(body)}
    : Http.Reply}

# LAW: a status without a body is sent with none, whatever the answer
law no_body_sent:
  for +status: U32
  for +body: Value.Json
  for +none: {Defs.is_bodiless(status) == True{} : Bool}
  {R.reply(R.Said{status, body}) == Http.Reply{status, [], ""} : Http.Reply}

# LAW: a status that no reply ends with is sent as 500
law no_status_sent:
  for +status: U32
  for +body: Value.Json
  for +other: {Defs.is_final(status) == False{} : Bool}
  for +has: {Defs.is_bodiless(status) == False{} : Bool}
  {R.reply(R.Said{status, body}) == Http.Reply{500,
    [Http.H{"content-type", "application/json"}], Json.print(body)}
    : Http.Reply}
