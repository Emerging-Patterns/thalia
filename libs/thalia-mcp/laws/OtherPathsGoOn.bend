# Only /mcp is the endpoint. A request whose target is another path, its query
# aside, is the app's: the app is asked once, with the method, the target, the
# headers and the body as they came, and its reply is the answer, as if the
# endpoint weren't there. /mcp is compared letter for letter, so /mcp/, /MCP and
# /%6dcp are the app's too.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ../src/step.bend as Step
import ../src/tools.bend as Tools

# LAW: another path is answered by the app
law other_paths_are_the_apps:
  for ~C: Data
  for ~app: Step.Serves(C)
  for ~endpoint: Step.Asked<C> -> Http.Request -> IO(Http.Reply)
  for +tools: Tools.Tools
  for +ctx: C
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for body: Bytes.Bytes
  for +other: {String.eq(Qs.target.path(target), "/mcp") == False{} : Bool}
  {Step.serve.by(~C, ~app, ~endpoint, tools, ctx, method, target, headers, body)
    == app(ctx, method, target, headers, body) : IO(Http.Reply)}
