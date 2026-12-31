# examples/api asked without a server, over a database in memory: each run
# starts with an empty one. It ends with exit code 1 at the first answer that is
# not the one wanted.
#
#   bend examples/api/test.bend
import Base
import ezhttp@0.62.0.0/src/http.bend as Msg
import ezhttp@0.62.0.0/src/wirespec.bend as Wire
import ../../../../main.bend as T
import ../../main.bend as Db
import ./main.bend as Api

# one request to the app over this database, its body labelled as JSON
def ask(+db: Db.Db, method: String, target: String, body: String) -> IO(Msg.Reply):
  T.serve("notes", "1.0.0", Api.routes(db), method, target,
    [Msg.H{"content-type", "application/json"}], Wire.wire.octets(body))

# a reply as one text: its status and its body
def line(reply: Msg.Reply) -> String:
  match reply:
    case Msg.Torn{why}:
      why
    case Msg.Reply{status, _, body}:
      U32.show(status) ++ " " ++ body

# ends the test unless the two are the same
def same(ok: Bool, want: String, got: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.die(Unit, 1, "wanted " ++ want ++ "\n   got " ++ got)

# one text is what is wanted of it
def must(+want: String, +got: String) -> IO(Unit):
  same(String.eq(want, got), want, got)

# asks, and holds the answer against the one wanted
def expect(want: String, act: IO(Msg.Reply)) -> IO(Unit):
  IO.bind(Msg.Reply, Unit, act, reply => must(want, line(reply)))

# says so when the database did not close
def closed(got: Db.Reply(Unit)) -> IO(Unit):
  match got:
    case Done{_}:
      IO.print("ok")
    case Fail{refusal}:
      IO.die(Unit, 1, "not closed: " ++ Db.why(refusal))

# the requests, in the order a client would make them
def asked(opened: Db.Reply(Db.Db)) -> IO(Unit):
  match opened:
    case Fail{refusal}:
      IO.die(Unit, 1, "not open: " ++ Db.why(refusal))
    case Done{+db}:
      do IO<Unit>:
        expect("200 []", ask(db, "GET", "/notes", ""))
        expect("201 {\"id\":1,\"text\":\"milk\"}",
          ask(db, "POST", "/notes", "{\"text\":\"milk\"}"))
        expect("200 [{\"id\":1,\"text\":\"milk\"}]",
          ask(db, "GET", "/notes", ""))
        expect("200 {\"id\":1,\"text\":\"milk\"}",
          ask(db, "GET", "/notes/1", ""))
        expect("404 {\"detail\":\"no such note\"}",
          ask(db, "GET", "/notes/2", ""))
        got : Db.Reply(Unit) <- Db.close(db)
        closed(got)

# opens a database in memory, with the app's own upgrades, and asks
def main() -> IO(Unit):
  IO.bind(Db.Reply(Db.Db), Unit,
    Db.open(":memory:", 1000, Api.upgrades(),
      [Api.add(), Api.every(), Api.one()]),
    opened => asked(opened))
