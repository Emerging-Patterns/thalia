# thalia-docs: a plugin of thalia's that serves a page where a person reads an
# API's endpoints and tries them. The page is one file that loads nothing: in
# the browser it asks for the openapi.json beside it, from the API's own origin.
#
#   T.serve_with([Docs.page("/docs")], ...)
import Base
import ezhttp@0.51.0.0/src/http.bend as Http
import ezhttp@0.51.0.0/src/qs.bend as Qs
import ./src/page.bend as Page

# --- where the API is, seen from the page ---

# one `../` for each `/` of a text
def ups(path: String) -> String:
  match path:
    case SNil{}:
      ""
    case SCon{ch, more}:
      Bool.pick(String, Char.is_eq('/', ch), "../", "") ++ ups(more)

# the way from a page at this path to the API's root, relative so that a proxy
# may serve the API under a prefix: a `../` for each `/` after the first
def root(path: String) -> String:
  match path:
    case SNil{}:
      "./"
    case SCon{_, more}:
      "./" ++ ups(more)

# --- the reply ---

# what the page is sent with: it may run its own script and style, ask its own
# origin, and be framed by nobody
def headers() -> List<&2, Http.Header>:  # noqa: L001 a constant, which tests/smoke.sh reads
  [Http.H{"content-type", "text/html; charset=utf-8"},
    Http.H{"content-security-policy", Page.policy()},
    Http.H{"x-content-type-options", "nosniff"},
    Http.H{"x-frame-options", "DENY"},
    Http.H{"referrer-policy", "no-referrer"}]

# the page served at this path
def served(+path: String) -> Http.Reply:  # noqa: L001 the checker can't go through its text
  Http.Reply{200, headers(), String.concat(List.append(&2, String, Page.before(),
    root(path) <> Page.after()))}

# --- the plugin ---

# whether a request's method asks for the page
def reads(+method: String) -> Bool:
  Bool.or(String.eq(method, "GET"), String.eq(method, "HEAD"))

# whether a request is for the page at this path: a GET or a HEAD of it,
# letter for letter as it was sent, whatever its query
def wanted(path: String, asked: Http.Request) -> Bool:
  match asked:
    case Http.Bad{_}:
      False{}
    case Http.Request{method, target, _, _}:
      Bool.and(reads(method), String.eq(Qs.target.path(target), path))

# the page, or what answers when it isn't asked for. The page is made only
# when it is: any other request pays nothing for it
def answered(
  here: Bool,
  shown: Unit -> Http.Reply,
  answer: Unit -> IO(Http.Reply)
) -> IO(Http.Reply):
  match here:
    case True{}:
      IO.pure(Http.Reply, shown(Unit{}))
    case False{}:
      answer(Unit{})

# the plugin at `path`, of whatever is shown there. The laws are of this, for
# every page: the checker need not go through the text of ours
def serving(
  +path: String,
  shown: Unit -> Http.Reply
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  asked => answer => answered(wanted(path, asked), shown, answer)

# the plugin: the page at `path`, such as "/docs"; every other request goes on
def page(  # noqa: L001 `serving` of `served`, whose text the checker can't go through
  +path: String
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  serving(path, _u => served(path))
