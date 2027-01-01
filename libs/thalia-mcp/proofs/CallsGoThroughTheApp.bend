# proofs of laws/CallsGoThroughTheApp.bend
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/wirespec.bend as Wire
import ezmcp@0.22.0.0/src/openapi.bend as Openapi
import ezmcp@0.22.0.0/src/rpc.bend as Rpc
import ../laws/CallsGoThroughTheApp.bend as Laws

def Laws.a_refused_call_asks_nothing(C, app, ctx, sent, ops, server, name, args, out, refused):
  %Equal.sym(Openapi.Plan, Openapi.plan(ops, name, args), Openapi.Refused{out}, refused)
    : {Openapi.run.on(_, method => target => headers => body =>
        app(ctx, method, target, List.append(&2, Http.Header, sent, headers), Wire.wire.octets(body)))
      == IO.pure(Rpc.Out, out) : IO(Rpc.Out)}
  {==}

def Laws.a_call_asks_the_app_once(C, app, ctx, sent, ops, server, name, args, method, target, headers, body, stands):
  %Equal.sym(Openapi.Plan, Openapi.plan(ops, name, args),
      Openapi.Ask{method, target, headers, body}, stands)
    : {Openapi.run.on(_, method => target => headers => body =>
        app(ctx, method, target, List.append(&2, Http.Header, sent, headers), Wire.wire.octets(body)))
      == IO.bind(Http.Reply, Rpc.Out,
        app(ctx, method, target, List.append(&2, Http.Header, sent, headers), Wire.wire.octets(body)),
        reply => IO.pure(Rpc.Out, Openapi.outcome(reply))) : IO(Rpc.Out)}
  {==}

def Laws.the_server_is_the_one_made(C, ctx, sent, ops, server):
  {==}
