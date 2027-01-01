# examples/demo: an API of notes whose routes are also the tools of an MCP
# server: a model adds, lists and deletes the same notes that HTTP clients do.
#
#   demo [PORT]    serve on 127.0.0.1:PORT, 8000 when it is absent
#
# There is no sign-in: whoever can reach the port can call every tool.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.62.0.0/main.bend as Http
import ezhttp@0.62.0.0/src/http.bend as Msg
import ezhttp@0.62.0.0/src/server.bend as Server
import ../../../../main.bend as T
import ../../main.bend as Mcp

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
def api(
  cell: Chan(Notes()),
  method: String,
  target: String,
  headers: List<&2, Msg.Header>,
  body: Bytes.Bytes
) -> IO(Msg.Reply):
  +notes = cell
  T.serve("notes", "1.0.0", routes(notes), method, target, headers, body)

# one request: an MCP client's at /mcp, or one of the API's
def handle(cell: Chan(Notes()), req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    Mcp.serve(~Chan(Notes()), ~api, Mcp.tools("A list of short notes."), cell,
      method, target, headers, body),
    Server.server.text)

# the port to serve on, 8000 unless one is given
def port(args: List<String>) -> U32:
  match args:
    case _program <> given <> _more:
      Maybe.default(&2, U32, U32.read(given), 8000)
    case _:
      8000

# serve until stopped
@unsafe def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    +cell : Chan(Notes()) <- Chan.new(Notes(), 1)
    _sent : Result<&1, &1, Notes(), Unit> <- Chan.send(Notes(), cell, [])
    Http.http.serve_forever_octets(~Chan(Notes()), ~handle, cell, "127.0.0.1",
      port(args), 0, 60000)
