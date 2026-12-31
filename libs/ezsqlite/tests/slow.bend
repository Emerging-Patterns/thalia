# GET /slow counts for seconds in SQLite, GET /health answers at once;
# tests/served.sh asks them side by side. It serves on 127.0.0.1:18768, with
# slow.db in the directory it runs in.
import Base
import ezhttp@0.61.0.0/main.bend as Http
import ezhttp@0.61.0.0/src/http.bend as Msg
import ezhttp@0.61.0.0/src/server.bend as Server
import ../../../main.bend as T
import ../main.bend as Db

# a number that takes seconds to count
def n() -> Db.Shape():
  Db.named("Count", Db.record([Db.field("n", Db.whole())]))

def slow() -> Db.Query():
  Db.select([], n(), "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < 30000000) SELECT count(*) AS n FROM c")

def answered(got: Db.Reply(List<&2, T.Of(n())>)) -> T.Reply<List<&2, T.Of(n())>>:
  match got:
    case Done{rows}:
      T.Ok{rows}
    case Fail{_}:
      T.No{500, "the database refused"}

def counted(+db: Db.Db) -> IO(T.Reply<List<&2, T.Of(n())>>):
  IO.bind(Db.Reply(List<&2, T.Of(n())>), T.Reply<List<&2, T.Of(n())>>,
    Db.read(List<&2, T.Of(n())>, db, conn => Db.all(slow(), conn)),
    got => IO.pure(T.Reply<List<&2, T.Of(n())>>, answered(got)))

def health() -> IO(T.Reply<List<&2, T.Of(n())>>):
  IO.pure(T.Reply<List<&2, T.Of(n())>>, T.Ok{Nil{}})

def routes(+db: Db.Db) -> List<&1, T.Route()>:
  [T.get("/slow", "slow", "Takes seconds.", [], T.list(n()), counted(db)),
    T.get("/health", "health", "Takes none.", [], T.list(n()), health())]

def handle(state: Db.Db, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  +db = state
  IO.bind(Msg.Reply, Server.Answer,
    T.serve("slow", "1.0.0", routes(db), method, target, headers, body),
    Server.server.text)

@unsafe def with(opened: Db.Reply(Db.Db)) -> IO(Unit):
  match opened:
    case Fail{refusal}:
      IO.print("not open: " ++ Db.why(refusal))
    case Done{db}:
      Http.http.serve_forever_octets(~Db.Db, ~handle, db, "127.0.0.1",
        18768, 0, 60000)

@unsafe def main() -> IO(Unit):
  IO.bind(Db.Reply(Db.Db), Unit, Db.open("slow.db", 1000, Nil{}, [slow()]),
    opened => with(opened))
