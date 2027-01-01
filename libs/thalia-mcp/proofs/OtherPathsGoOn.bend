# proofs of laws/OtherPathsGoOn.bend
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ../laws/OtherPathsGoOn.bend as Laws
import ../src/step.bend as Step

def Laws.other_paths_are_the_apps(C, app, endpoint, tools, ctx, method, target, headers, body, other):
  %Equal.sym(Bool, String.eq(Qs.target.path(target), "/mcp"), False{}, other)
    : {Step.serve.at(~C, ~app, ~endpoint, _, tools, ctx, method, target, (headers, body))
      == app(ctx, method, target, headers, body) : IO(Http.Reply)}
  {==}
