# The credentials of a request to /mcp are its Authorization fields, the name in
# any letters: all of them, as they came and in their order, so that an app that
# refuses two gets both. They go with the request for the document and with every
# tool call, so a tool can do what its caller could do over HTTP, and no more. No
# other field is handed on: not a Cookie, which a browser sends without being
# asked to.
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ../src/step.bend as Step

# LAW: an Authorization field is handed on as it is, before those after it
law authorization_is_handed_on:
  for +name: String
  for +value: String
  for +rest: List<&2, Http.Header>
  for +yes: {String.eq(String.to_lower(name), "authorization") == True{} : Bool}
  {Step.credentials(Http.H{name, value} <> rest)
    == Http.H{name, value} <> Step.credentials(rest) : List<&2, Http.Header>}

# LAW: any other field is not
law another_field_is_not:
  for +name: String
  for +value: String
  for +rest: List<&2, Http.Header>
  for +no: {String.eq(String.to_lower(name), "authorization") == False{} : Bool}
  {Step.credentials(Http.H{name, value} <> rest) == Step.credentials(rest)
    : List<&2, Http.Header>}
