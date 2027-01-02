# thalia-mcp

Makes the routes of a [thalia](https://github.com/Emerging-Patterns/thalia) API the tools of an [MCP](https://modelcontextprotocol.io) server as well, at `/mcp` on the same port, so that a model can call what HTTP clients call.

The tools are made from the API's own `/openapi.json`: a route's id is the tool's name, and its description and inputs are what the model reads. A call is answered by the route itself, with the same checks and plugins, and nothing goes over the network.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run), beside [thalia](https://github.com/Emerging-Patterns/thalia#install):

<!-- x-release-please-start-version -->
```bend
import thalia-plugin-mcp@0.1.0.0/main.bend as Mcp
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/thalia-plugin-mcp@0.1.0.0>.
<!-- x-release-please-end -->

### With ez

Start a project with [`ez`](https://github.com/Emerging-Patterns/ez), and add thalia, thalia-mcp, [ezhttp](https://github.com/Emerging-Patterns/ezhttp), the server in the example, and bend-kit-bytes, which has the type of a body:

```bash
git init myapp && cd myapp
ez init myapp
git add -A
ez add Emerging-Patterns/thalia
ez add Emerging-Patterns/thalia --package thalia-mcp
ez add ezhttp@0.62.0.0
ez add bend-kit-bytes@0.3.2.0
```

## Usage

Put this in `main.bend`, with your own import lines in place of those with `0x...`:

```bend
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/main.bend as Http
import ezhttp@0.62.0.0/src/http.bend as Msg
import ezhttp@0.62.0.0/src/server.bend as Server
import 0x.../main.bend as T  # your line for thalia
import 0x.../main.bend as Mcp  # your line for thalia-mcp

# every route
def routes() -> List<&1, T.Route()>:
  [T.get("/greet/{name}", "greet", "A greeting for somebody.",
      [T.path(T.needed("name", "who to greet", T.text()))], T.text(),
      name => IO.pure(T.Reply<String>, T.Ok{"hello " ++ name}))]

# what the routes answer, to HTTP and to a tool call alike
def api(
  _state: Unit,
  method: String,
  target: String,
  headers: List<&2, Msg.Header>,
  body: Bytes.Bytes
) -> IO(Msg.Reply):
  T.serve("demo", "1.0", routes(), method, target, headers, body)

# one request, from ezhttp's server
def handle(state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    Mcp.serve(~Unit, ~api, Mcp.tools("Greets people."), state, method, target,
      headers, body),
    Server.server.text)

# serve on 127.0.0.1:8000 until stopped
@unsafe def main() -> IO(Unit):
  Http.http.serve_forever_octets(~Unit, ~handle, Unit{}, "127.0.0.1", 8000, 0,
    60000)
```

```bash
git add -A
ez lock
ez build
./bin/myapp.out
```

Without ez, run it with `bend main.bend`.

Then give it to an MCP client, such as Claude Code:

```bash
claude mcp add --transport http demo http://127.0.0.1:8000/mcp
```

Without a plugin that asks who is there, whoever can reach the port can call every tool, as they can every route.

See [examples/demo/main.bend](examples/demo/main.bend) for an API that keeps notes.
