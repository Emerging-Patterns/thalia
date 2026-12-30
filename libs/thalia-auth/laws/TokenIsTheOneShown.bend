# The token a request shows is the text after `Bearer` and the spaces after it,
# one or more (RFC 6750 §2.1, RFC 9110 §11.4), in its header `Authorization`,
# the names of both in any letters. A tab is no space there. A request that has
# no such header, has two, or has one of another scheme shows none, so it can't
# be that the plugin reads one of two and a program behind it the other. Nor is
# a token empty, or two words.
#
# also rests on: ezhttp's laws/BearerIsAuthorization.bend (what its clients send)
import Base
import ezhttp@0.47.0.0/src/auth.bend as Client
import ezhttp@0.47.0.0/src/http.bend as Http
import ../src/token.bend as Token

# LAW (RFC 6750 §2.1): what a client of ezhttp's sends is read back
law sent_shown:
  for +ch: Char
  for +more: String
  for +clear: {Token.blank(SCon{ch, more}) == False{} : Bool}
  {Token.shown([Client.auth.bearer(SCon{ch, more})]) == Some{SCon{ch, more}}
    : Maybe<&2, String>}

# LAW: a space more after the scheme changes nothing, so any number of them do
law space_passed:
  for +rest: String
  {Token.only(["Bearer " ++ SCon{' ', rest}]) == Token.only(["Bearer " ++ rest])
    : Maybe<&2, String>}

# LAW: and what is after them is the token, unless it is empty or has a blank
law after_spaces:
  for +rest: String
  for +first: {String.starts_with(rest, " ") == False{} : Bool}
  {Token.only(["Bearer " ++ rest]) == Token.whole(rest) : Maybe<&2, String>}

# LAW: headers of other names are passed over
law others_passed:
  for +name: String
  for +value: String
  for +more: List<&2, Http.Header>
  for +other: {String.eq(String.to_lower(name), "authorization") == False{}
    : Bool}
  {Token.shown(Http.H{name, value} <> more) == Token.shown(more)
    : Maybe<&2, String>}

# LAW: when the last one is of another name too, there is none
law none_shown:
  for +name: String
  for +value: String
  for +other: {String.eq(String.to_lower(name), "authorization") == False{}
    : Bool}
  {Token.shown([Http.H{name, value}]) == None{} : Maybe<&2, String>}

# LAW: nor is there with two
law two_shown:
  for one: String
  for two: String
  for more: List<&2, String>
  {Token.only(one <> two <> more) == None{} : Maybe<&2, String>}

# LAW (RFC 9110 §11.1): nor with another scheme
law other_scheme:
  for +value: String
  for +other: {String.starts_with(String.to_lower(value), "bearer ") == False{}
    : Bool}
  {Token.only([value]) == None{} : Maybe<&2, String>}

# LAW: nor is a text with a blank one, or an empty one
law blank_none:
  for +txt: String
  for +blank: {Token.blank(txt) == True{} : Bool}
  {Token.whole(txt) == None{} : Maybe<&2, String>}
