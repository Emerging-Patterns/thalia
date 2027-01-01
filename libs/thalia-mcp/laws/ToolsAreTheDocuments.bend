# A request to /mcp is answered from the document the app gives whoever asks.
# The app is asked once for it: a GET of /openapi.json with the request's
# credentials (laws/OnlyAuthorizationIsHandedOn.bend) and no body. When the
# reply is a 200 whose body is JSON and every route that was named is in it
# (laws/OnlyChosenRoutesAreTools.bend), the endpoint answers, with the server of
# that document (ezmcp's laws/ServersFromDocuments.bend): its title, its version,
# the instructions, and the tools of the chosen operations. The endpoint is given
# the method, the headers and the body's text as they came, at /mcp without the
# query.
#
# Otherwise no tool is listed and none is run. A reply that is no 200, such as
# the 401 of an app that asks for a token, is the answer as it is, and so is a
# torn one. A 200 that is no JSON, or a named route that isn't there, is answered
# with a torn reply that says so, which ezhttp's server sends as a 500.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/src/held.bend as Held
import ezhttp@0.62.0.0/src/http.bend as Http
import ezhttp@0.62.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ezmcp@0.22.0.0/src/openapi.bend as Openapi
import ezmcp@0.22.0.0/src/server.bend as Server
import ../src/step.bend as Step
import ../src/tools.bend as Tools

# LAW: the app is asked for its document, and what it says decides
law the_document_is_asked_for:
  for ~C: Data
  for ~app: Step.Serves(C)
  for ~endpoint: Step.Asked<C> -> Http.Request -> IO(Http.Reply)
  for +tools: Tools.Tools
  for +ctx: C
  for +method: String
  for +target: String
  for +headers: List<&2, Http.Header>
  for +len: U32
  for words: Array<U32>
  for +here: {String.eq(Qs.target.path(target), "/mcp") == True{} : Bool}
  {Step.serve.by(~C, ~app, ~endpoint, tools, ctx, method, target, headers,
      Bytes.Bytes{len, words})
    == Step.asking(~C, ~app, ~endpoint, tools, ctx, method, headers,
      Held.held.text(Bytes.Bytes{len, words})) : IO(Http.Reply)}

# LAW: once, with the credentials, and no body
law asked_once:
  for ~C: Data
  for ~app: Step.Serves(C)
  for ~endpoint: Step.Asked<C> -> Http.Request -> IO(Http.Reply)
  for +tools: Tools.Tools
  for +ctx: C
  for +method: String
  for +headers: List<&2, Http.Header>
  for bytes: Bytes.Bytes
  for +text: String
  {Step.asking(~C, ~app, ~endpoint, tools, ctx, method, headers, (bytes, text))
    == IO.bind(Http.Reply, Http.Reply,
      app(ctx, "GET", "/openapi.json", Step.credentials(headers), Bytes.new(0)),
      told => Step.answered(~C, ~endpoint,
        Step.ready(~C, tools, ctx, Step.credentials(headers), told),
        Http.Request{method, "/mcp", headers, text})) : IO(Http.Reply)}

# LAW: the endpoint answers when there are tools to answer from
law the_endpoint_answers:
  for ~C: Data
  for ~endpoint: Step.Asked<C> -> Http.Request -> IO(Http.Reply)
  for +asked: Step.Asked<C>
  for +request: Http.Request
  {Step.answered(~C, ~endpoint, Step.Given{asked}, request)
    == endpoint(asked, request) : IO(Http.Reply)}

# LAW: and is not asked when there are none
law or_it_is_not_asked:
  for ~C: Data
  for ~endpoint: Step.Asked<C> -> Http.Request -> IO(Http.Reply)
  for +reply: Http.Reply
  for +request: Http.Request
  {Step.answered(~C, ~endpoint, Step.Instead{reply}, request)
    == IO.pure(Http.Reply, reply) : IO(Http.Reply)}

# LAW: a document that has every named route gives the server
law a_document_gives_the_server:
  for ~C: Data
  for +instructions: String
  for +which: Tools.Which
  for +ctx: C
  for +sent: List<&2, Http.Header>
  for +headers: List<&2, Http.Header>
  for +body: String
  for +document: Value.Json
  for +read: {Json.parse(body) == Some{document} : Maybe<&2, Value.Json>}
  for +there: {Tools.absent(which, Openapi.ops(document)) == None{}
    : Maybe<&2, String>}
  {Step.ready(~C, Tools.Tools{instructions, which}, ctx, sent,
      Http.Reply{200, headers, body})
    == Step.Given{Step.Asked{ctx, sent,
      Tools.chosen(which, Openapi.ops(document)),
      Server.Server{Openapi.str.at(Json.get(document, "info"), "title"),
        Openapi.str.at(Json.get(document, "info"), "version"), instructions,
        Openapi.tools(Tools.chosen(which, Openapi.ops(document)))}}}
    : Step.Ready<C>}

# LAW: one that lacks a named route gives none
law a_missing_route_is_told:
  for ~C: Data
  for +instructions: String
  for +which: Tools.Which
  for +ctx: C
  for +sent: List<&2, Http.Header>
  for +headers: List<&2, Http.Header>
  for +body: String
  for +document: Value.Json
  for +name: String
  for +read: {Json.parse(body) == Some{document} : Maybe<&2, Value.Json>}
  for +gone: {Tools.absent(which, Openapi.ops(document)) == Some{name}
    : Maybe<&2, String>}
  {Step.ready(~C, Tools.Tools{instructions, which}, ctx, sent,
      Http.Reply{200, headers, body})
    == Step.Instead{Http.Torn{"no tool is named " ++ name}} : Step.Ready<C>}

# LAW: a 200 that is no JSON gives none
law no_json_is_told:
  for ~C: Data
  for +tools: Tools.Tools
  for +ctx: C
  for +sent: List<&2, Http.Header>
  for +headers: List<&2, Http.Header>
  for +body: String
  for +unread: {Json.parse(body) == None{} : Maybe<&2, Value.Json>}
  {Step.ready(~C, tools, ctx, sent, Http.Reply{200, headers, body})
    == Step.Instead{Http.Torn{"/openapi.json is no JSON"}} : Step.Ready<C>}

# LAW: a reply that is no 200 is the answer
law a_refusal_is_the_answer:
  for ~C: Data
  for +tools: Tools.Tools
  for +ctx: C
  for +sent: List<&2, Http.Header>
  for +status: U32
  for +headers: List<&2, Http.Header>
  for +body: String
  for +not_ok: {U32.is_eq(status, 200) == False{} : Bool}
  {Step.ready(~C, tools, ctx, sent, Http.Reply{status, headers, body})
    == Step.Instead{Http.Reply{status, headers, body}} : Step.Ready<C>}

# LAW: and so is a torn one
law a_torn_reply_is_the_answer:
  for ~C: Data
  for +tools: Tools.Tools
  for +ctx: C
  for +sent: List<&2, Http.Header>
  for +why: String
  {Step.ready(~C, tools, ctx, sent, Http.Torn{why})
    == Step.Instead{Http.Torn{why}} : Step.Ready<C>}
