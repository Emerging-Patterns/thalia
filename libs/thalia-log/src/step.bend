# thalia-log/src/step: what the plugin does, with the writer of a line left
# open, so that a law can name it. main.bend gives it ezhttp's log, which is
# foreign code that no law loads.
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ./line.bend as Line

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
  write: String -> IO(Unit),
  asked: Http.Request,
  start: Nat,
  +reply: Http.Reply,
  end: Nat
) -> IO(Http.Reply):
  IO.bind(Unit, Http.Reply,
    write(Line.line(asked, status(reply), Nat.sub(end, start))),
    _u => IO.pure(Http.Reply, reply))

# the clock is read once the reply is there
def timed(
  write: String -> IO(Unit),
  asked: Http.Request,
  start: Nat,
  reply: Http.Reply
) -> IO(Http.Reply):
  IO.bind(Nat, Http.Reply, IO.now(), end =>
    written(write, asked, start, reply, end))

# the plugin over a writer: what answers is asked, and its reply handed on
# once its line is written
def requests.by(
  write: String -> IO(Unit)
) -> Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply):
  asked => answer =>
    IO.bind(Nat, Http.Reply, IO.now(), start =>
      IO.bind(Http.Reply, Http.Reply, answer(Unit{}), reply =>
        timed(write, asked, start, reply)))
