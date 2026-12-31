# With `bearer_for`, a request gets to the routes only with a token that the
# program finds good, unless it is for a route whose id the program listed.
# Which route it is for is not judged here: `asked` is asked about the
# request's method and target as they came, and thalia's is the lookup it
# answers by (thalia's laws/AskedRouteIsTheOneThatAnswers.bend), so that a path
# written another way can't be open for one and closed to the other. So a route
# that nobody listed is closed, and so is one whose id another route has, which
# is given as "".
#
# Where `asked` says that no route answers, a request is open only when it
# reads (GET or HEAD) one of the listed pages: so a page never opens a route.
# A closed request is judged as `bearer` judges one (OnlyGoodTokensGoOn): 401
# without a good token, whether there is such a path or not.
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ../main.bend as Auth
import ../src/openapi.bend as Openapi

# LAW: a request for a route that isn't listed is judged by its token
law unlisted_route_closed:
  for asked: Auth.Asked()
  for +open: List<&2, String>
  for pages: List<&2, String>
  for is_good: String -> IO(Bool)
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +body: String
  for answer: Unit -> IO(Http.Reply)
  for +id: String
  for rest: List<&2, Maybe<&2, String>>
  for said: {asked([(method, target)]) == Some{id} <> rest
    : List<&2, Maybe<&2, String>>}
  for +unlisted: {Openapi.listed(open, Some{id}) == False{} : Bool}
  {Auth.bearer_for(asked, open, pages, is_good)(
      Http.Request{method, target, headers, body})(answer)
    == Auth.answered(Auth.default_text(), False{},
      Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
    : IO(Http.Reply)}

# LAW: so is one that no route answers and that reads no listed page
law no_page_closed:
  for asked: Auth.Asked()
  for open: List<&2, String>
  for +pages: List<&2, String>
  for is_good: String -> IO(Bool)
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +body: String
  for answer: Unit -> IO(Http.Reply)
  for rest: List<&2, Maybe<&2, String>>
  for said: {asked([(method, target)]) == None{} <> rest
    : List<&2, Maybe<&2, String>>}
  for +no_page: {Auth.paged(pages, method, Qs.target.path(target)) == False{}
    : Bool}
  {Auth.bearer_for(asked, open, pages, is_good)(
      Http.Request{method, target, headers, body})(answer)
    == Auth.answered(Auth.default_text(), False{},
      Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
    : IO(Http.Reply)}

# LAW: and one that nothing is said of
law unsaid_closed:
  for asked: Auth.Asked()
  for open: List<&2, String>
  for pages: List<&2, String>
  for is_good: String -> IO(Bool)
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +body: String
  for answer: Unit -> IO(Http.Reply)
  for said: {asked([(method, target)]) == Nil{}
    : List<&2, Maybe<&2, String>>}
  {Auth.bearer_for(asked, open, pages, is_good)(
      Http.Request{method, target, headers, body})(answer)
    == Auth.answered(Auth.default_text(), False{},
      Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
    : IO(Http.Reply)}

# LAW: a request for a listed route is answered as without the plugin
law listed_route_open:
  for asked: Auth.Asked()
  for +open: List<&2, String>
  for pages: List<&2, String>
  for is_good: String -> IO(Bool)
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +body: String
  for answer: Unit -> IO(Http.Reply)
  for +id: String
  for rest: List<&2, Maybe<&2, String>>
  for said: {asked([(method, target)]) == Some{id} <> rest
    : List<&2, Maybe<&2, String>>}
  for +listed: {Openapi.listed(open, Some{id}) == True{} : Bool}
  {Auth.bearer_for(asked, open, pages, is_good)(
      Http.Request{method, target, headers, body})(answer) == answer(Unit{})
    : IO(Http.Reply)}

# LAW: so is one that reads a listed page where no route answers
law page_open:
  for asked: Auth.Asked()
  for open: List<&2, String>
  for +pages: List<&2, String>
  for is_good: String -> IO(Bool)
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +body: String
  for answer: Unit -> IO(Http.Reply)
  for rest: List<&2, Maybe<&2, String>>
  for said: {asked([(method, target)]) == None{} <> rest
    : List<&2, Maybe<&2, String>>}
  for +page: {Auth.paged(pages, method, Qs.target.path(target)) == True{} : Bool}
  {Auth.bearer_for(asked, open, pages, is_good)(
      Http.Request{method, target, headers, body})(answer) == answer(Unit{})
    : IO(Http.Reply)}

# LAW (RFC 6750 §3): a closed request without a token is 401
law closed_refused:
  for is_good: String -> IO(Bool)
  for answer: Unit -> IO(Http.Reply)
  {Auth.answered(Auth.default_text(), False{}, None{}, is_good, answer)
    == IO.pure(Http.Reply, Auth.refused("Bearer")) : IO(Http.Reply)}

# LAW: with one, what the program says of it decides
law closed_judged:
  for +token: String
  for is_good: String -> IO(Bool)
  for answer: Unit -> IO(Http.Reply)
  {Auth.answered(Auth.default_text(), False{}, Some{token}, is_good, answer)
    == IO.bind(Bool, Http.Reply, is_good(token),
      good => Auth.judged(Auth.default_text(), good, answer)) : IO(Http.Reply)}

# LAW: an id that isn't in the list isn't listed
law other_id_unlisted:
  for +open: List<&2, String>
  for +id: String
  for +other: {Openapi.among(id, open) == False{} : Bool}
  {Openapi.listed(open, Some{id}) == False{} : Bool}

# LAW: nor is "", whatever the list has
law blank_unlisted:
  for open: List<&2, String>
  {Openapi.listed(open, Some{""}) == False{} : Bool}

# LAW: a page is read: no other method opens one
law only_reading:
  for pages: List<&2, String>
  for +method: String
  for path: String
  for +no_get: {String.eq(method, "GET") == False{} : Bool}
  for +no_head: {String.eq(method, "HEAD") == False{} : Bool}
  {Auth.paged(pages, method, path) == False{} : Bool}

# LAW: and no path that isn't listed
law unlisted_page:
  for +pages: List<&2, String>
  for +method: String
  for +path: String
  for +unlisted: {Openapi.among(path, pages) == False{} : Bool}
  {Auth.paged(pages, method, path) == False{} : Bool}
