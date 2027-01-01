# thalia-mcp reference

| | |
| :-- | :-- |
| `serve(~C, ~app, tools, ctx, method, target, headers, body)` | answers one request, as `IO(Msg.Reply)`: an MCP client's at `/mcp`, and every other as `app` does |
| `tools(instructions)` | every route is a tool. `instructions` is what a model is told of the server as a whole, `""` for nothing |
| `tools.only(ids, instructions)` | only the routes of these ids |
| `tools.but(ids, instructions)` | every route but those of these ids |

`app` is a function of yours that answers a request with `T.serve`, `T.serve_with` or `T.serve_errors`. It is given `ctx` first, a value of the type `C`, such as [a database](../../../docs/reference.md#a-database-for-the-handlers), or `Unit{}` when there is none:

```bend
# what the routes answer
def api(
  db: Db.Db,
  method: String,
  target: String,
  headers: List<&2, Msg.Header>,
  body: Bytes.Bytes
) -> IO(Msg.Reply):
  T.serve("notes", "1.0.0", routes(db), method, target, headers, body)
```

`~api` has to be the name of a `def`, whose parameters have no `+`. To use one of them twice, bind it again inside: `+base = db`.

It is not a plugin for `T.serve_with`: a plugin isn't given the body, and the message of an MCP client is the body.

| A request | Answer |
| :-- | :-- |
| `POST /mcp`, with any query | the MCP server's |
| another method of `/mcp` | 405: there is no stream to open |
| `/mcp` from a page of another site (`Origin`) | 403, but for pages of this machine |
| any other path, `/mcp/` too | as `app` answers it |

A route declared at `/mcp` is never asked.

## What a tool is

The tools are the operations of the document that `app` answers at `/openapi.json`, by [ezmcp](https://github.com/Emerging-Patterns/ezmcp)'s OpenAPI adapter:

| Of the route | Of the tool |
| :-- | :-- |
| its id | the name. A character other than a letter, a digit, `_` or `-` becomes `_` |
| its description | the description |
| its path, query and header inputs | an argument each, by name, with its shape, bounds and description |
| its body inputs | one argument, `requestBody`, an object of them |
| a reply of 200 to 299 | the result: `structuredContent` too when it is an object |
| any other reply | a failed result (`isError`) of the reply's body, so that the model reads what was wrong |

So what a route says, of itself and of each input, is what a model goes by. The server's name and version are the document's title and version.

A cookie input is shown as an argument, but what is given for it isn't sent: a route that needs one can't be used as a tool.

## Which routes are tools

`tools.only` and `tools.but` take ids, as the tools are named. A route that isn't a tool isn't listed, and a call of it is refused as an unknown tool. It is still there over HTTP.

```bend
Mcp.tools.but(["health"], "A list of short notes.")
```

An id that no route has is an error: every request to `/mcp` is answered 500, `no tool is named helth`, until it is put right. So a route isn't shown to a model because its id was written wrong.

## Who may call

A request to `/mcp` brings its `Authorization` headers to `app`: with the request for the document, and with the tool call. With [thalia-auth](../../thalia-auth/) among the plugins of `app`, a client without a good token gets the 401 of `app` from `/mcp` too, and one with a good token can do by tools what it could do over HTTP.

```bash
claude mcp add --transport http notes http://127.0.0.1:8000/mcp --header "Authorization: Bearer <token>"
```

- When the list opens `"GET /openapi.json"`, whoever asks can list the tools. A call still needs the token, and without one it is a failed result with the text of the 401.
- No other header is handed on. A `Cookie` is not, as a browser sends it without being asked to.
- There is no OAuth: the client is given the token beforehand.

## With plugins

The plugins of `app` see what `app` is asked, not the request to `/mcp`:

| Plugin | |
| :-- | :-- |
| [thalia-log](../../thalia-log/) | writes a line for the document, `GET /openapi.json`, at each request to `/mcp`, and one for the route of a tool call |
| [thalia-cors](../../thalia-cors/) | says nothing for `/mcp`: pages of other sites can't use it |
| [thalia-docs](../../thalia-docs/)' `document` | keeps the document, which makes each request to `/mcp` cost less |

## What it costs

`app` is asked for its document at every request to `/mcp`, so that the tools are always those that the caller may see. CPU for one request, native build, each route a `POST` with a path input, a query input and a body:

| Routes | 10 | 50 | 100 |
| :-- | --: | --: | --: |
| A tool call | 1.5 ms | 9 ms | 20 ms |
| The list of tools | 1.5 ms | 11 ms | 25 ms |
| A tool call, with the document [kept](../../thalia-docs/docs/reference.md#keeping-the-document) | 0.8 ms | 4 ms | 9 ms |

Any other request costs a comparison of its path.

## Guarantees and limits

| | Law |
| :-- | :-- |
| A request for a path other than `/mcp` is answered by `app`, asked once with the request as it came | [OtherPathsGoOn](../laws/OtherPathsGoOn.bend) |
| The tools are made from the document that `app` gives the caller, and when it gives none its reply is the answer | [ToolsAreTheDocuments](../laws/ToolsAreTheDocuments.bend) |
| Exactly the chosen routes are tools, no other can be called, and an id that no route has is told | [OnlyChosenRoutesAreTools](../laws/OnlyChosenRoutesAreTools.bend) |
| A tool call asks `app` once, for the request it stands for, and a refused one not at all | [CallsGoThroughTheApp](../laws/CallsGoThroughTheApp.bend) |
| `Authorization` is handed on as it came, and no other header | [OnlyAuthorizationIsHandedOn](../laws/OnlyAuthorizationIsHandedOn.bend) |

That `serve` gives `/mcp` to ezmcp's server is not proved, as its module has foreign code: [tests/smoke.sh](../tests/smoke.sh) and [tests/guarded.sh](../tests/guarded.sh) ask a server. What ezmcp makes of a message is under [its own laws](https://github.com/Emerging-Patterns/ezmcp/tree/main/laws).

- It has tools only: no prompts, resources, sessions or streams.
- A long answer is handed on whole. Give a route that can answer much an input that limits it.
- An argument is checked against the type of its input before `app` is asked, and by the route for everything else.
