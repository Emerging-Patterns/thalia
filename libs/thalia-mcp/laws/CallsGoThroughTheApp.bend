# A tool call is the request it stands for, asked of the app itself: the same
# routes, checks and plugins that answer HTTP clients answer it, and nothing
# goes over the network. The call is ezmcp's `openapi.run` over the chosen
# operations, so the app is asked exactly when the tool is one of them and its
# arguments fit and fill its path, and then once (ezmcp's
# laws/CallsSendOnlyWhatFits.bend); its reply becomes the result as ezmcp's
# laws/CallRepliesBecomeResults.bend says. The app gets the request's method and
# target, its body as the octets of its text, and its headers after the
# credentials of the MCP request (laws/OnlyAuthorizationIsHandedOn.bend).
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/wirespec.bend as Wire
import ezjson@1.15.0.0/src/value.bend as Value
import ezmcp@0.22.0.0/src/openapi.bend as Openapi
import ezmcp@0.22.0.0/src/rpc.bend as Rpc
import ezmcp@0.22.0.0/src/server.bend as Server
import ../src/step.bend as Step

# LAW: a call that is refused asks nothing of the app
law a_refused_call_asks_nothing:
  for ~C: Data
  for ~app: Step.Serves(C)
  for +ctx: C
  for +sent: List<&2, Http.Header>
  for +ops: List<&2, Openapi.Op>
  for +server: Server.Server
  for +name: String
  for +args: Value.Json
  for +out: Rpc.Out
  for +refused: {Openapi.plan(ops, name, args) == Openapi.Refused{out}
    : Openapi.Plan}
  {Step.call(~C, ~app, Step.Asked{ctx, sent, ops, server}, name, args)
    == IO.pure(Rpc.Out, out) : IO(Rpc.Out)}

# LAW: any other asks the app once, for the request it stands for
law a_call_asks_the_app_once:
  for ~C: Data
  for ~app: Step.Serves(C)
  for +ctx: C
  for +sent: List<&2, Http.Header>
  for +ops: List<&2, Openapi.Op>
  for +server: Server.Server
  for +name: String
  for +args: Value.Json
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +body: String
  for +stands: {Openapi.plan(ops, name, args)
    == Openapi.Ask{method, target, headers, body} : Openapi.Plan}
  {Step.call(~C, ~app, Step.Asked{ctx, sent, ops, server}, name, args)
    == IO.bind(Http.Reply, Rpc.Out,
      app(ctx, method, target, List.append(&2, Http.Header, sent, headers),
        Wire.wire.octets(body)),
      reply => IO.pure(Rpc.Out, Openapi.outcome(reply))) : IO(Rpc.Out)}

# LAW: the endpoint lists the tools of the server it was given
law the_server_is_the_one_made:
  for ~C: Data
  for +ctx: C
  for +sent: List<&2, Http.Header>
  for +ops: List<&2, Openapi.Op>
  for +server: Server.Server
  {Step.server_of(~C, Step.Asked{ctx, sent, ops, server}) == server
    : Server.Server}
