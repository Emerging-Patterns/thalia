# thalia-log: a plugin of thalia's that writes a line to stdout for each request
# answered: its method, its path, the status and the milliseconds it took.
#
#   T.serve_with([Log.requests()], ...)
import Base
import ezhttp@0.49.0.0/src/http.bend as Http
import ./src/line.bend as Line

# the status that a reply is answered with: a torn one is a 500
def status(reply: Http.Reply) -> U32:
  match reply:
    case Http.Torn{_}:
      500
    case Http.Reply{code, _, _}:
      code

# the line of a request that was answered between `start` and `end`, in
# milliseconds of `IO.now`, then its reply
def written(
  asked: Http.Request,
  start: Nat,
  +reply: Http.Reply,
  end: Nat
) -> IO(Http.Reply):
  IO.bind(Unit, Http.Reply,
    IO.print(Line.line(asked, status(reply), Nat.sub(end, start))),
    _u => IO.pure(Http.Reply, reply))

# the clock is read once the reply is there
def timed(
  asked: Http.Request,
  start: Nat,
  reply: Http.Reply
) -> IO(Http.Reply):
  IO.bind(Nat, Http.Reply, IO.now(), end => written(asked, start, reply, end))

# the plugin: what answers is asked, and its reply handed on once its line is
# written
def requests() -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  asked => answer =>
    IO.bind(Nat, Http.Reply, IO.now(), start =>
      IO.bind(Http.Reply, Http.Reply, answer(Unit{}), reply =>
        timed(asked, start, reply)))
