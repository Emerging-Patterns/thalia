# A house's rooms and how warm they are: an example of an API with a path, a
# query and a body. It keeps nothing: a room that is made is only answered.
#
#   bend examples/rooms/main.bend -o rooms && ./rooms 8000
#   curl 'http://127.0.0.1:8000/rooms?below=0&kind=attic'
import Base
import ezhttp@0.36.0.0/main.bend as Http
import ezhttp@0.36.0.0/src/http.bend as Msg
import ezhttp@0.36.0.0/src/server.bend as Server
import ../../main.bend as T

# --- what is told of a room ---

# where a room is
def kind() -> T.Shape():
  T.one_of(["cellar", "kitchen", "attic"])

# how warm it can be
def degrees() -> T.Shape():
  T.integer.between(T.minus(40), T.plus(60))

# a room, as it is answered
def room() -> T.Shape():
  T.named("Room", T.record([
    T.field("id", T.whole()),
    T.field("name", T.text()),
    T.field("kind", kind()),
    T.needed("degrees", "in °C", degrees()),
    T.optional("note", "", T.text())]))

# --- the house ---

# a room, as the program has it
type Room is Data:
  Room{id: U32, name: String, kind: String, degrees: T.Int()}

# the rooms there are
def house() -> List<&2, Room>:
  [Room{1, "Pantry", "cellar", T.plus(9)},
    Room{2, "Galley", "kitchen", T.plus(21)},
    Room{3, "Loft", "attic", T.minus(3)}]

# a room as an answer: each field by its name
def shown(from: Room) -> T.Of(room()):
  Room{id, name, kind, degrees} = from
  T.make(room())("id", id, "name", name, "kind", kind, "degrees", degrees,
    "note", None{})

# whether a room is of this kind, when one is asked for
def is_kind(kind: String, wanted: Maybe<&2, String>) -> Bool:
  match wanted:
    case None{}:
      True{}
    case Some{wanted}:
      String.eq(kind, wanted)

# the rooms of a kind that are colder than this
def colder(
  rooms: List<&2, Room>,
  +wanted: Maybe<&2, String>,
  +below: T.Int()
) -> List<&2, T.Of(room())>:
  match rooms:
    case Nil{}:
      Nil{}
    case Con{Room{+id, +name, +kind, +degrees}, more}:
      +rest = colder(more, wanted, below)
      Bool.pick(List<&2, T.Of(room())>,
        Bool.and(is_kind(kind, wanted), T.is_less(degrees, below)),
        shown(Room{id, name, kind, degrees}) <> rest, rest)

# the first of these rooms, when there is one
def first(rooms: List<&2, Room>, +wanted: U32) -> T.Reply<T.Of(room())>:
  match rooms:
    case Nil{}:
      T.No{404, "no room " ++ U32.show(wanted)}
    case Con{found, _}:
      T.Ok{shown(found)}

# the rooms of this number
def numbered(rooms: List<&2, Room>, +wanted: U32) -> List<&2, Room>:
  match rooms:
    case Nil{}:
      Nil{}
    case Con{Room{+id, +name, +kind, +degrees}, more}:
      +rest = numbered(more, wanted)
      Bool.pick(List<&2, Room>, U32.is_eq(id, wanted),
        Room{id, name, kind, degrees} <> rest, rest)

# --- handlers ---

# one room
def show(+id: U32) -> IO(T.Reply<T.Of(room())>):
  IO.pure(T.Reply<T.Of(room())>, first(numbered(house(), id), id))

# rooms by kind and warmth
def search(
  +wanted: Maybe<&2, String>,
  +below: T.Int()
) -> IO(T.Reply<List<&2, T.Of(room())>>):
  IO.pure(T.Reply<List<&2, T.Of(room())>>,
    T.Ok{colder(house(), wanted, below)})

# a new room
def create(
  +name: String,
  +kind: String,
  +degrees: T.Int(),
  +note: Maybe<&2, String>
) -> IO(T.Reply<T.Of(room())>):
  IO.pure(T.Reply<T.Of(room())>, T.Ok{T.make(room())("id", 4, "name", name,
    "kind", kind, "degrees", degrees, "note", note)})

# --- the API ---

# every route: its path, its name for programs, what it says to people, its
# inputs, its answer and its handler, which takes the inputs in that order
def routes() -> List<&1, T.Route()>:
  [T.get("/rooms/{id}", "get_room", "A room by its number.",
      [T.path(T.field("id", T.whole()))], room(), show),
    T.get("/rooms", "find_rooms", "The rooms colder than a temperature.",
      [T.query(T.optional("kind", "only of this kind", kind())),
        T.query(T.or("below", "in °C", degrees(), T.plus(60)))],
      T.list(room()), search),
    T.route("POST", "/rooms", "add_room", "Add a room.",
      [T.body(T.field("name", T.text())), T.body(T.field("kind", kind())),
        T.body(T.field("degrees", degrees())),
        T.body(T.optional("note", "", T.text()))],
      201, room(), create)]

# one request, by ezhttp's server
def handle(_state: Unit, req: Server.Req) -> IO(Server.Answer):
  Server.Req{method, target, _headers, body, _bytes} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve("rooms", "1.0.0", routes(), method, target, body), Server.server.text)

# the port to serve on, 8000 unless one is given
def port(args: List<String>) -> U32:
  match args:
    case _prog <> given <> _more:
      Maybe.default(&2, U32, U32.read(given), 8000)
    case _:
      8000

# serve until stopped
@unsafe def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(),
    args => Http.http.serve_forever_with(~Unit, ~handle, Unit{}, "127.0.0.1",
      port(args), 0))
