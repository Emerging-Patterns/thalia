# examples/mcp: a thalia app that is an MCP server too. Its routes are the
# tools: a model adds, lists and deletes the same notes that HTTP clients do.
#
#   bend examples/mcp/main.bend -o mcp
#   ./mcp [PORT]    serve on 127.0.0.1:PORT, 8000 when it is absent
#   claude mcp add --transport http notes http://127.0.0.1:8000/mcp
#
# The last line gives it to Claude Code; /mcp is the MCP endpoint. There is no
# sign-in: whoever can reach the port can call every tool.
import Base
import ezhttp@0.60.0.0/main.bend as Http
import ezhttp@0.60.0.0/src/http.bend as Msg
import ezhttp@0.60.0.0/src/qs.bend as Qs
import ezhttp@0.60.0.0/src/server.bend as Server
import ezhttp@0.60.0.0/src/wirespec.bend as Wire
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ezmcp@0.18.0.0/main.bend as Mcp
import ezmcp@0.18.0.0/src/openapi.bend as Openapi
import ezmcp@0.18.0.0/src/rpc.bend as Rpc
import ezmcp@0.18.0.0/src/server.bend as Tools
import ../../main.bend as T

# a note, as a client sees one
def note() -> T.Shape():
  T.named("Note", T.record([
    T.field("id", T.whole()),
    T.field("text", T.text())]))

# The notes are places, oldest first: a note's id is its place, and a deleted
# note leaves its place empty, so no id is given twice.
def Notes() -> Data:
  List<&2, Maybe<&2, T.Of(note())>>

# They are the one value in a channel. `change` takes them out, `step` makes the
# new ones and an answer, and `back` puts them back. Until then any other
# request that wants them waits.
def back(~A: Data, +cell: Chan(Notes()), made: Notes() & A) -> IO(A):
  (notes, answer) = made
  IO.bind(Result<&1, &1, Notes(), Unit>, A, Chan.send(Notes(), cell, notes), _sent => IO.pure(A, answer))

# one request's turn with the notes
def change(~A: Data, +cell: Chan(Notes()), step: Notes() -> Notes() & A) -> IO(A):
  IO.bind(Maybe<&1, Notes()>, A, Chan.recv(Notes(), cell),
    got => back(~A, cell, step(Maybe.default(&1, Notes(), got, []))))

# the notes in the places that have one
def present(notes: Notes()) -> List<&2, T.Of(note())>:
  match notes:
    case []:
      []
    case None{} <> rest:
      present(rest)
    case Some{found} <> rest:
      found <> present(rest)

# every note there is
def list(notes: Notes()) -> Notes() & T.Reply<List<&2, T.Of(note())>>:
  +kept : Notes() = notes
  (kept, T.Ok{present(kept)})

# keeps a new note, in the next place
def add(+text: String, notes: Notes()) -> Notes() & T.Reply<T.Of(note())>:
  +kept : Notes() = notes
  +id : U32 = U32.from_nat(List.length(&2, Maybe<&2, T.Of(note())>, kept))
  +new : T.Of(note()) = T.make(note())("id", id, "text", text)
  (List.append(&2, Maybe<&2, T.Of(note())>, kept, [Some{new}]), T.Ok{new})

# empties the place of that id, if there is one
def delete(id: U32, notes: Notes()) -> Notes() & T.Reply<Unit>:
  (List.set(&2, Maybe<&2, T.Of(note())>, notes, U32.to_nat(id), None{}), T.Ok{Unit{}})

# the routes. What each says, of itself and of its inputs, is what a model reads
def routes(+cell: Chan(Notes())) -> List<&1, T.Route()>:
  [T.get("/notes", "list_notes", "Every note that is kept, oldest first, with its id.",
      [], T.list(note()), change(~T.Reply<List<&2, T.Of(note())>>, cell, list)),
    T.post("/notes", "add_note", "Keeps a new note and gives it back with its id.",
      [T.body(T.needed("text", "what to remember, 1 to 200 characters", T.text.between(1, 200)))],
      note(), text => change(~T.Reply<T.Of(note())>, cell, add(text))),
    T.delete("/notes/{id}", "delete_note", "Deletes the note with this id, if there is one.",
      [T.path(T.needed("id", "the note's id, as list_notes shows it", T.whole()))],
      id => change(~T.Reply<Unit>, cell, delete(id)))]

# what the routes answer, to HTTP and to a tool call alike
def api(+cell: Chan(Notes()), req: Server.Raw) -> IO(Msg.Reply):
  Server.Raw{method, target, headers, body} = req
  T.serve("notes", "1.0.0", routes(cell), method, target, headers, body)

# what the endpoint needs: the notes, and the operations of the API's own
# document with the server that lists them as tools
type Shared is Data:
  Shared{cell: Chan(Notes()), ops: List<&2, Openapi.Op>, tools: Tools.Server}

# makes them from the reply of /openapi.json
def shared(+cell: Chan(Notes()), reply: Msg.Reply) -> Shared:
  match reply:
    case Msg.Reply{_status, _headers, body}:
      +document = Maybe.default(&2, Value.Json, Json.parse(body), Json.null())
      Shared{cell, Mcp.openapi.ops(document),
        Mcp.openapi.server(document, "A list of short notes.")}
    case Msg.Torn{_why}:
      Shared{cell, [], Mcp.server("notes", "1.0.0", "", [])}

# the server the endpoint lists the tools from
def tools(shared: Shared) -> Tools.Server:
  match shared:
    case Shared{_cell, _ops, tools}:
      tools

# one tool call: ezmcp checks the arguments and builds the request the call
# stands for, and the routes answer it with no network
def call(shared: Shared, name: String, args: Value.Json) -> IO(Rpc.Out):
  match shared:
    case Shared{cell, ops, _tools}:
      Mcp.openapi.run(ops, name, args, method => target => headers => body =>
        api(cell, Server.Raw{method, target, headers, Wire.wire.octets(body)}))

# one request: /mcp is ezmcp's, every other path the API's
def dispatch(mcp: Bool, shared: Shared, req: Server.Raw) -> IO(Server.Answer):
  match mcp shared:
    case True{} state:
      IO.bind(Msg.Reply, Server.Answer, Mcp.http.handle_from(~Shared, ~tools, ~call,
        ~"/mcp", ~[], state, Server.server.plain(Server.server.req(req))), Server.server.text)
    case False{} Shared{cell, _ops, _tools}:
      IO.bind(Msg.Reply, Server.Answer, api(cell, req), Server.server.text)

# one request, as ezhttp's server read it
def handle(shared: Shared, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, +target, headers, body} = req
  dispatch(String.eq(Qs.target.path(target), "/mcp"), shared,
    Server.Raw{method, target, headers, body})

# the port to serve on, 8000 unless one is given
def port(args: List<String>) -> U32:
  match args:
    case _program <> given <> _more:
      Maybe.default(&2, U32, U32.read(given), 8000)
    case _:
      8000

@unsafe def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    +cell : Chan(Notes()) <- Chan.new(Notes(), 1)
    _sent : Result<&1, &1, Notes(), Unit> <- Chan.send(Notes(), cell, [])
    document : Msg.Reply <- api(cell,
      Server.Raw{"GET", "/openapi.json", [], Wire.wire.octets("")})
    Http.http.serve_forever_octets(~Shared, ~handle, shared(cell, document),
      "127.0.0.1", port(args), 0, 60000)
