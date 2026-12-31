# A request gets to the routes only with a token that the program finds good,
# unless it is one that the program opened. Without a token the program
# isn't asked: the answer is 401. With one it is asked about that token, once,
# and what it says decides. An open request is one that an entry of the
# program's list opens (laws/OpenEntryNamesItsMethod.bend), its path letter for
# letter as the request has it, so a path that was forgotten, or is written
# another way, needs a token. Which token a request shows is said by
# laws/TokenIsTheOneShown.bend.
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ../main.bend as Auth

# LAW (RFC 6750 §3): without a token it is 401, and what answers isn't asked
law none_refused:
  for +open: List<&2, String>
  for is_good: String -> IO(Bool)
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for closed: {Auth.opened(open, asked) == False{} : Bool}
  for none: {Auth.token(asked) == None{} : Maybe<&2, String>}
  {Auth.bearer(open, is_good)(asked)(answer)
    == IO.pure(Http.Reply, Auth.refused("Bearer")) : IO(Http.Reply)}

# LAW: with one, what the program says of it decides
law token_judged:
  for +open: List<&2, String>
  for is_good: String -> IO(Bool)
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +token: String
  for closed: {Auth.opened(open, asked) == False{} : Bool}
  for shown: {Auth.token(asked) == Some{token} : Maybe<&2, String>}
  {Auth.bearer(open, is_good)(asked)(answer)
    == IO.bind(Bool, Http.Reply, is_good(token),
      good => Auth.judged(Auth.default_text(), good, answer)) : IO(Http.Reply)}

# LAW (RFC 6750 §3.1): one that isn't good is 401, and what answers isn't asked
law bad_refused:
  for answer: Unit -> IO(Http.Reply)
  {Auth.judged(Auth.default_text(), False{}, answer) == IO.pure(Http.Reply,
    Auth.refused("Bearer error=\"invalid_token\"")) : IO(Http.Reply)}

# LAW: one that is good is answered as it would be without the plugin
law good_goes_on:
  for answer: Unit -> IO(Http.Reply)
  {Auth.judged(Auth.default_text(), True{}, answer) == answer(Unit{}) : IO(Http.Reply)}

# LAW: so is a request that is open, whatever it shows
law open_goes_on:
  for +open: List<&2, String>
  for is_good: String -> IO(Bool)
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for opened: {Auth.opened(open, asked) == True{} : Bool}
  {Auth.bearer(open, is_good)(asked)(answer) == answer(Unit{})
    : IO(Http.Reply)}

# LAW: when nothing is opened, no request is open
law all_closed:
  for asked: Http.Request
  {Auth.opened([], asked) == False{} : Bool}
