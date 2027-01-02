# thalia-mcp: makes the routes of a thalia API the tools of an MCP server.
#
# The server is at /mcp on the app's own port. The tools are made from the app's
# /openapi.json, and a call of one is answered by the app as the same request
# over HTTP is.
#
#   def api(db: Db, method: String, target: String, headers: List<&2, Msg.Header>,
#     body: Bytes.Bytes) -> IO(Msg.Reply):
#     T.serve("notes", "1.0", routes(db), method, target, headers, body)
#
#   Mcp.serve(~Db, ~api, Mcp.tools("A list of notes."), db, method, target,
#     headers, body)
#
# Trusted, not proved: `serve` gives src/step.bend ezmcp's `http.handle_from` for
# the endpoint, with the path /mcp, no origin but those of this machine, and
# src/step.bend's `server_of` and `call` for its server and its runner. What
# ezmcp makes of a request is its own laws'.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/http.bend as Http
import ezmcp@0.22.0.0/main.bend as Mcp
import ./src/step.bend as Step
import ./src/tools.bend as Tools

# --- which routes are tools ---

# every route a tool. The instructions are what a model is told of the server,
# "" for nothing
def tools(instructions: String) -> Tools.Tools:  # noqa: L001 the Tools.Tools constructor
  Tools.Tools{instructions, Tools.All{}}

# only the routes of these ids: `Mcp.tools.only(["list_notes"], "A list of notes.")`
def tools.only(ids: List<&2, String>, instructions: String) -> Tools.Tools:
  Tools.Tools{instructions, Tools.Only{ids}}

# every route but those of these ids: `Mcp.tools.but(["health"], "A list of notes.")`
def tools.but(ids: List<&2, String>, instructions: String) -> Tools.Tools:
  Tools.Tools{instructions, Tools.But{ids}}

# --- one request ---

# what ezmcp answers to a request to the endpoint
def endpoint(  # noqa: L001 foreign
  ~C: Data,
  ~app: Step.Serves(C),
  asked: Step.Asked<C>,
  request: Http.Request
) -> IO(Http.Reply):
  Mcp.http.handle_from(~Step.Asked<C>, ~(it => Step.server_of(~C, it)),
    ~(it => name => args => Step.call(~C, ~app, it, name, args)), ~"/mcp", ~[],
    asked, request)

# what an app with these tools answers to a request: `app` is given `ctx`, a
# value of the program's own such as its database, and the request, and answers
# it with `T.serve`. A request to /mcp is an MCP client's, every other is the
# app's
def serve(  # noqa: L001 foreign
  ~C: Data,
  ~app: Step.Serves(C),
  tools: Tools.Tools,
  +ctx: C,
  method: String,
  +target: String,
  +headers: List<&2, Http.Header>,
  body: Bytes.Bytes
) -> IO(Http.Reply):
  Step.serve.by(~C, ~app, ~(it => asked => endpoint(~C, ~app, it, asked)), tools,
    ctx, method, target, headers, body)
