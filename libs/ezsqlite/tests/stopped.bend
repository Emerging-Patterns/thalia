# A served database that is told to stop (SIGTERM) while the WAL is emptied and
# requests wait, closed once the serve has returned. tests/served.sh asks it.
#
#   stopped PORT FILE            the long steps end by themselves, so the serve
#                                returns once every request is answered
#   stopped PORT FILE outlived   the long steps outlast the stop, which gives up
#                                on them after 1 s: they are let go only once
#                                `close` is asked, with the WAL still to empty
import Base
import ezhttp@0.57.0.0/main.bend as Http
import ezhttp@0.57.0.0/src/http.bend as Msg
import ezhttp@0.57.0.0/src/server.bend as Server
import ../../../main.bend as T
import ../main.bend as Db

def n() -> Db.Shape():
  Db.named("N", Db.record([Db.field("n", Db.whole())]))

def count() -> Db.Query():
  Db.select([], n(), "SELECT count(*) AS n FROM t")

def fill() -> Db.Query():
  Db.change([], Db.nothing(),
    "INSERT OR REPLACE INTO t VALUES (1, randomblob(4000000))")

def note() -> Db.Query():
  Db.change([], Db.nothing(), "INSERT OR REPLACE INTO t VALUES (2, x'00')")

def answered(-A: Data, got: Db.Reply(A)) -> T.Reply<A>:
  match got:
    case Done{value}:
      T.Ok{value}
    case Fail{refusal}:
      T.No{500, Db.why(refusal)}

def told(-A: Data, step: IO(Db.Reply(A))) -> IO(T.Reply<A>):
  IO.bind(Db.Reply(A), T.Reply<A>, step,
    got => IO.pure(T.Reply<A>, answered(A, got)))

def rows(conn: Db.Conn) -> IO(Db.Reply(List<&2, T.Of(n())>)):
  Db.all(count(), conn)

# the rows, saying that the step ran: said on the connection, so before `close`
# can end
def ran(says: String, conn: Db.Conn) -> IO(Db.Reply(List<&2, T.Of(n())>)):
  IO.bind(Unit, Db.Reply(List<&2, T.Of(n())>), IO.print("ran " ++ says),
    _u => rows(conn))

def held(go: Maybe<&2, Chan(Unit)>) -> IO(Unit):
  match go:
    case None{}:
      IO.sleep(6000)
    case Some{go}:
      IO.bind(Maybe<&1, Unit>, Unit, Chan.recv(Unit, go),
        _u => IO.pure(Unit, Unit{}))

# a reading step that stays on its connection: for 6 s, or until it is let go
def stayed(
  go: Maybe<&2, Chan(Unit)>,
  conn: Db.Conn
) -> IO(Db.Reply(List<&2, T.Of(n())>)):
  IO.bind(Unit, Db.Reply(List<&2, T.Of(n())>), held(go),
    _u => ran("long", conn))

def long(
  +db: Db.Db,
  +go: Maybe<&2, Chan(Unit)>
) -> IO(T.Reply<List<&2, T.Of(n())>>):
  told(List<&2, T.Of(n())>,
    Db.read(List<&2, T.Of(n())>, db, conn => stayed(go, conn)))

def marked(+db: Db.Db) -> IO(T.Reply<List<&2, T.Of(n())>>):
  told(List<&2, T.Of(n())>,
    Db.read_slow(List<&2, T.Of(n())>, db, conn => ran("marked", conn)))

def counted(+db: Db.Db) -> IO(T.Reply<List<&2, T.Of(n())>>):
  told(List<&2, T.Of(n())>,
    Db.read(List<&2, T.Of(n())>, db, conn => ran("count", conn)))

def filled(+db: Db.Db) -> IO(T.Reply<List<&2, T.Of(n())>>):
  told(List<&2, T.Of(n())>,
    Db.write(List<&2, T.Of(n())>, db, +conn =>
      Db.then(U32, List<&2, T.Of(n())>, Db.run(fill(), conn),
        _n => rows(conn))))

# the file, and in `outlived` what lets the long steps go
type State is Data:
  State{db: Db.Db, go: Maybe<&2, Chan(Unit)>}

# a write that leaves next to nothing for `close` to carry into the file, which
# has 1 s for all of it once the stop has given up
def noted(+db: Db.Db) -> IO(T.Reply<List<&2, T.Of(n())>>):
  told(List<&2, T.Of(n())>,
    Db.write(List<&2, T.Of(n())>, db, +conn =>
      Db.then(U32, List<&2, T.Of(n())>, Db.run(note(), conn),
        _n => rows(conn))))

def routes(+db: Db.Db, +go: Maybe<&2, Chan(Unit)>) -> List<&1, T.Route()>:
  [T.route("POST", "/fill", "fill", "Writes 4 MB.", [], 200, T.list(n()),
      filled(db)),
    T.route("POST", "/note", "note", "Writes a byte.", [], 200, T.list(n()),
      noted(db)),
    T.get("/long", "long", "Stays.", [], T.list(n()), long(db, go)),
    T.get("/marked", "marked", "A marked step.", [], T.list(n()), marked(db)),
    T.get("/count", "count", "A step.", [], T.list(n()), counted(db))]

def served(state: State, req: Server.Raw) -> IO(Server.Answer):
  State{+db, +go} = state
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve("stopped", "1.0.0", routes(db, go), method, target, headers, body),
    Server.server.text)

def handle(state: State, req: Server.Raw) -> IO(Server.Answer):
  served(state, req)

def closed(got: Maybe<&1, Db.Reply(Unit)>) -> IO(Unit):
  match got:
    case Some{Done{_}}:
      IO.print("closed")
    case Some{Fail{refusal}}:
      IO.print("not closed: " ++ Db.why(refusal))
    case None{}:
      IO.print("not closed: no answer")

def after(got: Db.Reply(List<&2, T.Of(n())>)) -> IO(Unit):
  match got:
    case Done{_}:
      IO.print("after: answered")
    case Fail{refusal}:
      IO.print("after: " ++ Db.why(refusal))

# lets both long steps go, where they wait to be
def let.go(go: Maybe<&2, Chan(Unit)>) -> IO(Unit):
  match go:
    case None{}:
      IO.pure(Unit, Unit{})
    case Some{+go}:
      do IO<Unit>:
        _one : Result<&1, &1, Unit, Unit> <- Chan.send(Unit, go, Unit{})
        _two : Result<&1, &1, Unit, Unit> <- Chan.send(Unit, go, Unit{})
        return Unit{}

@unsafe def with(
  port: U32,
  +go: Maybe<&2, Chan(Unit)>,
  opened: Db.Reply(Db.Db)
) -> IO(Unit):
  match opened:
    case Fail{refusal}:
      IO.print("not open: " ++ Db.why(refusal))
    case Done{+db}:
      do IO<Unit>:
        Http.http.serve_forever_octets(~State, ~handle, State{db, go},
          "127.0.0.1", port, 0, 60000)
        IO.print("served")
        over : Chan(Db.Reply(Unit)) <- IO.fork(Db.Reply(Unit), Db.close(db))
        IO.sleep(20)
        let.go(go)
        got : Maybe<&1, Db.Reply(Unit)> <- Chan.recv(Db.Reply(Unit), over)
        closed(got)
        late : Db.Reply(List<&2, T.Of(n())>) <- Db.read(List<&2, T.Of(n())>,
          db, conn => rows(conn))
        after(late)

@unsafe def run(
  port: U32,
  file: String,
  go: Maybe<&2, Chan(Unit)>
) -> IO(Unit):
  IO.bind(Db.Reply(Db.Db), Unit,
    Db.open(file, 7000, [["CREATE TABLE t (id INTEGER PRIMARY KEY, b BLOB)"]],
      [count(), fill(), note()]),
    opened => with(port, go, opened))

@unsafe def outlived(port: U32, file: String) -> IO(Unit):
  do IO<Unit>:
    Http.http.stop.within(1000)
    go : Chan(Unit) <- Chan.new(Unit, 2)
    run(port, file, Some{go})

@unsafe def given(args: List<String>) -> IO(Unit):
  match args:
    case _prog <> port <> file <> Nil{}:
      run(Maybe.default(&2, U32, U32.read(port), 0), file, None{})
    case _prog <> port <> file <> _outlived <> _more:
      outlived(Maybe.default(&2, U32, U32.read(port), 0), file)
    case _:
      IO.print("stopped PORT FILE [outlived]")

@unsafe def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => given(args))
