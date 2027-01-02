# thalia-docs: serves Scalar or Swagger UI for a thalia API.
#
# Plugins of thalia's for the pages where a person reads an API's endpoints and
# tries them. Each page is a few lines of HTML that load the project's own files
# (src/pins.bend: from a CDN, at one version, held to a hash) and point them at
# the openapi.json beside the page.
#
#   T.serve_with([Docs.scalar("/docs")], ...)
#   T.serve_with([Docs.swagger("/docs")], ...)
#
# And, for an API with many routes, one that keeps the OpenAPI document: thalia
# builds it at every request for it. It is made once, before serving, and
# answered from then on.
#
#   made : Msg.Reply <- Docs.prepared(T.serve_with([], "demo", "1.0", routes()))
#   ...
#   T.serve_with([Docs.document(made)], "demo", "1.0", routes(), ...)
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ./src/pins.bend as Pins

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

# --- what goes into a page ---

# one character as `escaped` writes it
def escaped.one(+ch: Char) -> String:
  Bool.pick(String, Char.is_eq('&', ch), "&amp;",
    Bool.pick(String, Char.is_eq('"', ch), "&quot;",
      Bool.pick(String, Char.is_eq('\'', ch), "&#39;",
        Bool.pick(String, Char.is_eq('<', ch), "&lt;",
          Bool.pick(String, Char.is_eq('>', ch), "&gt;", SCon{ch, SNil{}})))))

# a text as it is written inside an HTML attribute
def escaped(text: String) -> String:
  match text:
    case SNil{}:
      ""
    case SCon{+ch, more}:
      escaped.one(ch) ++ escaped(more)

# one character as `sourced` writes it
def sourced.one(+ch: Char) -> String:
  Bool.pick(String, Char.is_eq(';', ch), "%3B",
    Bool.pick(String, Char.is_eq(',', ch), "%2C",
      Bool.pick(String, Char.is_eq(' ', ch), "%20", SCon{ch, SNil{}})))

# an address as a source of the policy: what would end the source or the
# directive is written as its code
def sourced(text: String) -> String:
  match text:
    case SNil{}:
      ""
    case SCon{+ch, more}:
      sourced.one(ch) ++ sourced(more)

# the source of an address that names a host, or else of the page's own origin
def source.of(named: Bool, address: String) -> String:
  match named:
    case True{}:
      sourced(address)
    case False{}:
      "'self'"

# the source that lets the file at an address load
def source(+address: String) -> String:
  source.of(
    Bool.or(String.starts_with(address, "https://"), String.starts_with(address, "http://")),
    address)

# the start of both pages. The empty icon keeps a browser from asking for one
def top() -> String:
  String.concat([
    "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n",
    "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n",
    "<title>API reference</title>\n<link rel=\"icon\" href=\"data:,\">\n"])

# --- the reply ---

# a page with the policy it is sent with: scripts and styles as said here, its
# own origin to ask, and framed by nobody
def reply(sources: String, page: String) -> Http.Reply:
  Http.Reply{200,
    [Http.H{"content-type", "text/html; charset=utf-8"},
      Http.H{"content-security-policy",
        String.concat(["default-src 'none'; ", sources,
          "; img-src data:; connect-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'"])},
      Http.H{"x-content-type-options", "nosniff"},
      Http.H{"x-frame-options", "DENY"},
      Http.H{"referrer-policy", "no-referrer"}],
    page}

# --- Scalar ---

# what starts Scalar: it takes the document's address from the page, has
# requests go beside the document, and leaves out what would send either
# elsewhere. Scalar is given the whole address: it loses the "../" of a
# relative one
def scalar.start() -> String:
  String.concat([
    "\nconst at = document.getElementById(\"app\");\n",
    "const api = new URL(at.dataset.url, location.href);\n",
    "Scalar.createApiReference(at, {\n",
    "  url: api.href,\n",
    "  servers: [{ url: new URL(\".\", api).href.slice(0, -1) }],\n",
    "  telemetry: false,\n",
    "  agent: { disabled: true },\n",
    "  mcp: { disabled: true },\n",
    "  showDeveloperTools: \"never\",\n",
    "  hideClientButton: true,\n",
    "  hideOpenInAiLinks: true,\n",
    "});\n"])

# the hash of `scalar.start()`, which tests/smoke.sh holds it to
def scalar.hash() -> String:
  "'sha256-EL7lHJysuEO7zbrkN7cWmT9IsilPCn1JC7N1VHb9EzE='"

# Scalar's page
def scalar.page(way: String, script: String) -> String:
  String.concat([top(), "</head>\n<body>\n",
    "<div id=\"app\" data-url=\"", way, "openapi.json\"></div>\n",
    "<script src=\"", escaped(script), "\"\n  integrity=\"", Pins.pins.scalar.script(),
    "\" crossorigin=\"anonymous\"></script>\n",
    "<script>", scalar.start(), "</script>\n</body>\n</html>\n"])

# Scalar's reply for a page at `path`, its script in `folder`. Scalar makes its
# style as it runs, so the policy must allow inline styles
def scalar.reply(folder: String, path: String) -> Http.Reply:
  +script = folder ++ "standalone.js"
  reply(String.concat(["script-src ", source(script), " ", scalar.hash(), "; style-src 'unsafe-inline'"]),
    scalar.page(root(path), script))

# --- Swagger UI ---

# what starts Swagger UI: it takes the document's address from the page, follows
# the browser's colours, asks no validator, and has requests go beside the
# document when the document names no server
def swagger.start() -> String:
  String.concat([
    "\nconst at = document.getElementById(\"swagger-ui\");\n",
    "const api = new URL(at.dataset.url, location.href).href;\n",
    "if (matchMedia(\"(prefers-color-scheme: dark)\").matches) {\n",
    "  document.documentElement.classList.add(\"dark-mode\");\n",
    "}\n",
    "SwaggerUIBundle({\n",
    "  url: api,\n",
    "  domNode: at,\n",
    "  validatorUrl: null,\n",
    "  responseInterceptor: (got) => {\n",
    "    if (got.url === api && got.body && !got.body.servers) {\n",
    "      got.body.servers = [{ url: new URL(\".\", api).href.slice(0, -1) }];\n",
    "      got.text = got.data = JSON.stringify(got.body);\n",
    "    }\n",
    "    return got;\n",
    "  },\n",
    "});\n"])

# the hash of `swagger.start()`, which tests/smoke.sh holds it to
def swagger.hash() -> String:
  "'sha256-h1rxD/hF9Q6qeCoClEcJuUFIrgalimXO4MraihYhFnU='"

# Swagger UI's page
def swagger.page(way: String, +folder: String) -> String:
  String.concat([top(),
    "<link rel=\"stylesheet\" href=\"", escaped(folder ++ "swagger-ui.css"), "\"\n  integrity=\"",
    Pins.pins.swagger.style(), "\" crossorigin=\"anonymous\">\n</head>\n<body>\n",
    "<div id=\"swagger-ui\" data-url=\"", way, "openapi.json\"></div>\n",
    "<script src=\"", escaped(folder ++ "swagger-ui-bundle.js"), "\"\n  integrity=\"",
    Pins.pins.swagger.script(), "\" crossorigin=\"anonymous\"></script>\n",
    "<script>", swagger.start(), "</script>\n</body>\n</html>\n"])

# Swagger UI's reply for a page at `path`, its files in `folder`
def swagger.reply(+folder: String, path: String) -> Http.Reply:
  reply(String.concat(["script-src ", source(folder ++ "swagger-ui-bundle.js"), " ", swagger.hash(),
      "; style-src ", source(folder ++ "swagger-ui.css")]),
    swagger.page(root(path), folder))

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

# Scalar at `path`, such as "/docs", its script in the folder `folder`: a full
# address, or a path on the API's own origin, ending in "/"
def scalar.from(
  +path: String,
  +folder: String
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  serving(path, _u => scalar.reply(folder, path))

# Scalar at `path`, from the CDN; every other request goes on
def scalar(  # noqa: L001 `scalar.from` the folder of src/pins.bend
  path: String
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  scalar.from(path, Pins.pins.scalar())

# Swagger UI at `path`, its script and style in the folder `folder`
def swagger.from(
  +path: String,
  +folder: String
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  serving(path, _u => swagger.reply(folder, path))

# Swagger UI at `path`, from the CDN; every other request goes on
def swagger(  # noqa: L001 `swagger.from` the folder of src/pins.bend
  path: String
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  swagger.from(path, Pins.pins.swagger())

# --- the document, made once ---

# an app's serve call of a request, its method, target, headers and body still
# to be given: that of `T.serve_with`. The marks of its parameters are part of
# its type
def Serve() -> Type:
  @+method: String -> @+target: String -> @+headers: List<&2, Http.Header>
    -> Bytes.Bytes -> IO(Http.Reply)

# that of `T.serve_errors` and of `T.serve`, which have no marks
def Unmarked() -> Type:
  String -> String -> List<&2, Http.Header> -> Bytes.Bytes -> IO(Http.Reply)

# the reply that an app's serve call gives to a GET of the document, with no
# headers: `serve` is `T.serve_with` without its last four arguments
def prepared(serve: Serve()) -> IO(Http.Reply):
  serve("GET", "/openapi.json", Nil{}, Bytes.new(0))

# the same of `T.serve_errors` without its last four arguments, and of `T.serve`
def prepared.errors(serve: Unmarked()) -> IO(Http.Reply):
  serve("GET", "/openapi.json", Nil{}, Bytes.new(0))

# whether a reply is a document to keep: a 200
def whole(made: Http.Reply) -> Bool:
  match made:
    case Http.Reply{status, _, _}:
      U32.is_eq(status, 200)
    case Http.Torn{_}:
      False{}

# the plugin that answers a GET or a HEAD of /openapi.json with the reply that
# was made. One that isn't a 200 is not kept: the request goes on, as every
# other does. It answers whoever gets to it, so list it after what asks for a
# token
def document(
  +made: Http.Reply
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  asked => answer =>
    answered(Bool.and(wanted("/openapi.json", asked), whole(made)), _u => made,
      answer)
