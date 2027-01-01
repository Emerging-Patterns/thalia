# proofs of laws/ToolsAreTheDocuments.bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/held.bend as Held
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ezmcp@0.22.0.0/src/openapi.bend as Openapi
import ../laws/ToolsAreTheDocuments.bend as Laws
import ../src/step.bend as Step
import ../src/tools.bend as Tools

def Laws.the_document_is_asked_for(C, app, endpoint, tools, ctx, method, target, headers, len, words, here):
  %Equal.sym(Bool, String.eq(Qs.target.path(target), "/mcp"), True{}, here)
    : {Step.serve.at(~C, ~app, ~endpoint, _, tools, ctx, method, target, (headers, Bytes.Bytes{len, words}))
      == Step.asking(~C, ~app, ~endpoint, tools, ctx, method, headers,
        Held.held.text(Bytes.Bytes{len, words})) : IO(Http.Reply)}
  {==}

def Laws.asked_once(C, app, endpoint, tools, ctx, method, headers, bytes, text):
  {==}

def Laws.the_endpoint_answers(C, endpoint, asked, request):
  {==}

def Laws.or_it_is_not_asked(C, endpoint, reply, request):
  {==}

def Laws.a_document_gives_the_server(C, instructions, which, ctx, sent, headers, body, document, read, there):
  +ops = Openapi.ops(document)
  +made : Step.Ready<C> = Step.Given{Step.Asked{ctx, sent, Tools.chosen(which, ops),
    Step.server(document, instructions, Tools.chosen(which, ops))}}
  %Equal.sym(Maybe<&2, Value.Json>, Json.parse(body), Some{document}, read)
    : {Step.ready.read(~C, _, Tools.Tools{instructions, which}, ctx, sent) == made : Step.Ready<C>}
  %Equal.sym(Maybe<&2, String>, Tools.absent(which, ops), None{}, there)
    : {Step.ready.named(~C, _, ctx, sent, Tools.chosen(which, ops), document, instructions)
      == made : Step.Ready<C>}
  {==}

def Laws.a_missing_route_is_told(C, instructions, which, ctx, sent, headers, body, document, name, read, gone):
  +ops = Openapi.ops(document)
  +told : Step.Ready<C> = Step.Instead{Http.Torn{"no tool is named " ++ name}}
  %Equal.sym(Maybe<&2, Value.Json>, Json.parse(body), Some{document}, read)
    : {Step.ready.read(~C, _, Tools.Tools{instructions, which}, ctx, sent) == told : Step.Ready<C>}
  %Equal.sym(Maybe<&2, String>, Tools.absent(which, ops), Some{name}, gone)
    : {Step.ready.named(~C, _, ctx, sent, Tools.chosen(which, ops), document, instructions)
      == told : Step.Ready<C>}
  {==}

def Laws.no_json_is_told(C, tools, ctx, sent, headers, body, unread):
  %Equal.sym(Maybe<&2, Value.Json>, Json.parse(body), None{}, unread)
    : {Step.ready.read(~C, _, tools, ctx, sent)
      == Step.Instead{Http.Torn{"/openapi.json is no JSON"}} : Step.Ready<C>}
  {==}

def Laws.a_refusal_is_the_answer(C, tools, ctx, sent, status, headers, body, not_ok):
  %Equal.sym(Bool, U32.is_eq(status, 200), False{}, not_ok)
    : {Step.ready.ok(~C, _, tools, ctx, sent, status, headers, body)
      == Step.Instead{Http.Reply{status, headers, body}} : Step.Ready<C>}
  {==}

def Laws.a_torn_reply_is_the_answer(C, tools, ctx, sent, why):
  {==}
