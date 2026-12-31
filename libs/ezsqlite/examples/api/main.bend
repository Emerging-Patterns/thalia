# examples/api: notes in a SQLite file, served by thalia.
#
#   api [PORT [FILE]]    serve on 127.0.0.1:PORT, with the notes in FILE;
#                        8000 and notes.db when they are absent
#
#   POST /notes        a new note, answered 201
#   GET  /notes        every note
#   GET  /notes/{id}   one note, or 404
#
# On SIGTERM or SIGINT it answers the requests it has begun and closes the
# file (Linux).
import Base
import ezhttp@0.60.0.0/main.bend as Http
import ezhttp@0.60.0.0/src/http.bend as Msg
import ezhttp@0.60.0.0/src/log.bend as Log
import ezhttp@0.60.0.0/src/server.bend as Server
import ../../../../main.bend as T
import ../../main.bend as Db

# --- the database ---

# a note: the shape of a row, and of an answer
def note() -> Db.Shape():
  Db.named("Note", Db.record([
    Db.field("id", Db.whole()),
    Db.field("text", Db.text())]))

# what makes the file, and brings an older one up to date
def upgrades() -> List<&2, List<&2, String>>:
  [["CREATE TABLE notes (id INTEGER PRIMARY KEY, text TEXT NOT NULL)"]]

# a new note, which gives its row
def add() -> Db.Query():
  Db.insert("notes", Db.only(note(), ["text"]), note(), "")

# every note
def every() -> Db.Query():
  Db.select([], note(), "SELECT * FROM notes ORDER BY id")

# the note of an id
def one() -> Db.Query():
  Db.select([Db.field("id", Db.whole())], note(),
    "SELECT * FROM notes WHERE id = :id")

# --- the handlers ---

# what a step answered, as a handler's answer. Why the database refused goes to
# stderr, as a line that is dropped if it can't be written; the client gets only
# the status, since that text can hold values of a row
def answered(-A: Data, got: Db.Reply(A)) -> IO(T.Reply<A>):
  match got:
    case Done{value}:
      IO.pure(T.Reply<A>, T.Ok{value})
    case Fail{+refusal}:
      IO.bind(Unit, T.Reply<A>, Log.log.err(Db.why(refusal)), _u =>
        IO.pure(T.Reply<A>,
          T.No{Db.status(refusal), "the database refused"}))

# runs a step and answers it
def told(-A: Data, step: IO(Db.Reply(A))) -> IO(T.Reply<A>):
  IO.bind(Db.Reply(A), T.Reply<A>, step, got => answered(A, got))

# a row that may not be there
def found(got: Maybe<&2, T.Of(note())>) -> T.Reply<T.Of(note())>:
  match got:
    case None{}:
      T.No{404, "no such note"}
    case Some{row}:
      T.Ok{row}

# adds a note
def create(+db: Db.Db, +text: String) -> IO(T.Reply<List<&2, T.Of(note())>>):
  told(List<&2, T.Of(note())>,
    Db.write(List<&2, T.Of(note())>, db, conn =>
      Db.all(add(), conn)("text", text)))

# the one row an insert gives
def first(rows: List<&2, T.Of(note())>) -> T.Reply<T.Of(note())>:
  match rows:
    case Nil{}:
      T.No{500, "nothing was added"}
    case Con{row, _}:
      T.Ok{row}

# every note
def list(+db: Db.Db) -> IO(T.Reply<List<&2, T.Of(note())>>):
  told(List<&2, T.Of(note())>,
    Db.read(List<&2, T.Of(note())>, db, conn => Db.all(every(), conn)))

# one note
def show(+db: Db.Db, +id: U32) -> IO(T.Reply<T.Of(note())>):
  T.then(Maybe<&2, T.Of(note())>, T.Of(note()),
    told(Maybe<&2, T.Of(note())>,
      Db.read(Maybe<&2, T.Of(note())>, db, conn =>
        Db.first(one(), conn)("id", id))),
    got => IO.pure(T.Reply<T.Of(note())>, found(got)))

# adds a note and answers its row
def added(+db: Db.Db, +text: String) -> IO(T.Reply<T.Of(note())>):
  T.then(List<&2, T.Of(note())>, T.Of(note()), create(db, text),
    rows => IO.pure(T.Reply<T.Of(note())>, first(rows)))

# --- the API ---

# every route, over the open file
def routes(+db: Db.Db) -> List<&1, T.Route()>:
  [T.route("POST", "/notes", "add", "A new note.",
      [T.body(T.field("text", T.text()))], 201, note(), added(db)),
    T.get("/notes", "list", "Every note.", [], T.list(note()), list(db)),
    T.refuses([(404, "No such note.")],
      T.get("/notes/{id}", "show", "One note.",
        [T.path(T.field("id", T.whole()))], note(), show(db)))]

# one request, by ezhttp's server, which hands every handler the open file
def handle(state: Db.Db, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  +db = state
  IO.bind(Msg.Reply, Server.Answer,
    T.serve("notes", "1.0.0", routes(db), method, target, headers, body),
    Server.server.text)

# the port to serve on, 8000 unless one is given
def port(args: List<String>) -> U32:
  match args:
    case _prog <> given <> _more:
      Maybe.default(&2, U32, U32.read(given), 8000)
    case _:
      8000

# the file of the notes
def file(args: List<String>) -> String:
  match args:
    case _prog <> _port <> given <> _more:
      given
    case _:
      "notes.db"

# says so when the file did not close
def closed(got: Db.Reply(Unit)) -> IO(Unit):
  match got:
    case Done{_}:
      IO.pure(Unit, Unit{})
    case Fail{refusal}:
      IO.print("not closed: " ++ Db.why(refusal))

# serves, once the file is open, and closes it when the serve is told to stop.
# A file that doesn't open ends the program with status 1, so that whatever runs
# it sees that it isn't serving
@unsafe def with(args: List<String>, opened: Db.Reply(Db.Db)) -> IO(Unit):
  match opened:
    case Fail{refusal}:
      IO.die(Unit, 1, "not open: " ++ Db.why(refusal))
    case Done{+db}:
      do IO<Unit>:
        Http.http.serve_forever_octets(~Db.Db, ~handle, db, "127.0.0.1",
          port(args), 0, 60000)
        got : Db.Reply(Unit) <- Db.close(db)
        closed(got)

# opens the file and serves until stopped
@unsafe def main() -> IO(Unit):
  do IO<Unit>:
    +args : List<String> <- IO.args()
    db : Db.Reply(Db.Db) <- Db.open(file(args), 1000, upgrades(),
      [add(), every(), one()])
    with(args, db)
