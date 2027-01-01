# thalia-mcp/src/step: what is done with a request, with the endpoint that speaks
# MCP left open, so that a law can name it. main.bend gives it ezmcp's, whose
# module has foreign code, which no law loads.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/held.bend as Held
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ezhttp@0.62.0.0/src/wirespec.bend as Wire
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ezmcp@0.22.0.0/src/openapi.bend as Openapi
import ezmcp@0.22.0.0/src/rpc.bend as Rpc
import ezmcp@0.22.0.0/src/server.bend as Server
import ./tools.bend as Tools

# what answers a request of an app's, given the app's own value, a method, a
# target, headers and a body
def Serves(C: Data) -> Type:
  C -> String -> String -> List<&2, Http.Header> -> Bytes.Bytes -> IO(Http.Reply)

# what a request to the endpoint is answered from: the app's own value, the
# credentials it came with, the operations that are tools, and the server of them
type Asked<-C: Data> is Data:
  Asked{ctx: C, sent: List<&2, Http.Header>, ops: List<&2, Openapi.Op>,
    server: Server.Server}

# that, or the reply when there is no document to answer from
type Ready<-C: Data> is Data:
  Given{asked: Asked<C>}
  Instead{reply: Http.Reply}

# --- credentials ---

def credentials.at(
  yes: Bool,
  name: String,
  value: String,
  rest: List<&2, Http.Header>
) -> List<&2, Http.Header>:
  match yes:
    case True{}:
      Http.H{name, value} <> rest
    case False{}:
      rest

# the Authorization fields of a request, as they came
def credentials(headers: List<&2, Http.Header>) -> List<&2, Http.Header>:
  match headers:
    case []:
      []
    case Http.H{+name, value} <> rest:
      credentials.at(String.eq(String.to_lower(name), "authorization"), name,
        value, credentials(rest))

# --- the document ---

# the server of a document whose tools are these operations
def server(
  +document: Value.Json,
  instructions: String,
  ops: List<&2, Openapi.Op>
) -> Server.Server:
  +info = Json.get(document, "info")
  Server.Server{Openapi.str.at(info, "title"), Openapi.str.at(info, "version"),
    instructions, Openapi.tools(ops)}

# what to answer from, unless a name that was given is no operation's
def ready.named(
  ~C: Data,
  absent: Maybe<&2, String>,
  ctx: C,
  sent: List<&2, Http.Header>,
  +ops: List<&2, Openapi.Op>,
  document: Value.Json,
  instructions: String
) -> Ready<C>:
  match absent:
    case Some{name}:
      Instead{Http.Torn{"no tool is named " ++ name}}
    case None{}:
      Given{Asked{ctx, sent, ops, server(document, instructions, ops)}}

# what to answer from, unless the document is no JSON
def ready.read(
  ~C: Data,
  read: Maybe<&2, Value.Json>,
  tools: Tools.Tools,
  ctx: C,
  sent: List<&2, Http.Header>
) -> Ready<C>:
  match read:
    case None{}:
      Instead{Http.Torn{"/openapi.json is no JSON"}}
    case Some{+document}:
      Tools.Tools{instructions, +which} = tools
      +ops = Openapi.ops(document)
      ready.named(~C, Tools.absent(which, ops), ctx, sent,
        Tools.chosen(which, ops), document, instructions)

# what to answer from, unless the app answers no 200
def ready.ok(
  ~C: Data,
  ok: Bool,
  tools: Tools.Tools,
  ctx: C,
  sent: List<&2, Http.Header>,
  status: U32,
  headers: List<&2, Http.Header>,
  +body: String
) -> Ready<C>:
  match ok:
    case False{}:
      Instead{Http.Reply{status, headers, body}}
    case True{}:
      ready.read(~C, Json.parse(body), tools, ctx, sent)

# what to answer from, by the app's reply to a GET of its document
def ready(
  ~C: Data,
  tools: Tools.Tools,
  ctx: C,
  sent: List<&2, Http.Header>,
  told: Http.Reply
) -> Ready<C>:
  match told:
    case Http.Torn{why}:
      Instead{Http.Torn{why}}
    case Http.Reply{+status, headers, body}:
      ready.ok(~C, U32.is_eq(status, 200), tools, ctx, sent, status, headers,
        body)

# --- a request ---

# the endpoint's answer, or the reply there is in its place
def answered(
  ~C: Data,
  ~endpoint: Asked<C> -> Http.Request -> IO(Http.Reply),
  got: Ready<C>,
  request: Http.Request
) -> IO(Http.Reply):
  match got:
    case Given{asked}:
      endpoint(asked, request)
    case Instead{reply}:
      IO.pure(Http.Reply, reply)

# a request to the endpoint, its body read as text: the app is asked for its
# document first
def asking(
  ~C: Data,
  ~app: Serves(C),
  ~endpoint: Asked<C> -> Http.Request -> IO(Http.Reply),
  tools: Tools.Tools,
  +ctx: C,
  method: String,
  +headers: List<&2, Http.Header>,
  read: Bytes.Bytes & String
) -> IO(Http.Reply):
  (_bytes, text) = read
  +sent = credentials(headers)
  IO.bind(Http.Reply, Http.Reply,
    app(ctx, "GET", "/openapi.json", sent, Bytes.new(0)),
    told => answered(~C, ~endpoint, ready(~C, tools, ctx, sent, told),
      Http.Request{method, "/mcp", headers, text}))

def serve.at(
  ~C: Data,
  ~app: Serves(C),
  ~endpoint: Asked<C> -> Http.Request -> IO(Http.Reply),
  here: Bool,
  tools: Tools.Tools,
  +ctx: C,
  method: String,
  target: String,
  rest: List<&2, Http.Header> & Bytes.Bytes
) -> IO(Http.Reply):
  match here:
    case True{}:
      (+headers, body) = rest
      asking(~C, ~app, ~endpoint, tools, ctx, method, headers,
        Held.held.text(body))
    case False{}:
      (headers, body) = rest
      app(ctx, method, target, headers, body)

# a request: the endpoint's when its path is /mcp, else the app's
def serve.by(
  ~C: Data,
  ~app: Serves(C),
  ~endpoint: Asked<C> -> Http.Request -> IO(Http.Reply),
  tools: Tools.Tools,
  +ctx: C,
  method: String,
  +target: String,
  +headers: List<&2, Http.Header>,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  serve.at(~C, ~app, ~endpoint, String.eq(Qs.target.path(target), "/mcp"), tools,
    ctx, method, target, (headers, body))

# --- a tool call ---

# the server that the endpoint answers for
def server_of(~C: Data, asked: Asked<C>) -> Server.Server:
  match asked:
    case Asked{_ctx, _sent, _ops, made}:
      made

# one call of a tool: its request asked of the app, with the credentials
def call(
  ~C: Data,
  ~app: Serves(C),
  asked: Asked<C>,
  name: String,
  args: Value.Json
) -> IO(Rpc.Out):
  match asked:
    case Asked{+ctx, +sent, ops, _server}:
      Openapi.run(ops, name, args, method => target => headers => body =>
        app(ctx, method, target, List.append(&2, Http.Header, sent, headers),
          Wire.wire.octets(body)))
