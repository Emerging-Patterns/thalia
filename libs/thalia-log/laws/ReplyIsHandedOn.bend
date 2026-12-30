# What answers a request is asked once, and its reply is handed on as it is.
# After it is there, one line is written for the request, with the reply's
# status, 500 for a reply that is torn, as ezhttp's server answers one, and
# with the milliseconds from before it was asked to after. That the clock and
# the printing do what Base says of them is not proved.
import Base
import ezhttp@0.45.0.0/src/http.bend as Http
import ../main.bend as Log
import ../src/line.bend as Line

# LAW: the plugin reads the clock, asks, reads it again, writes and hands on
law asked_once:
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  {Log.requests()(asked)(answer)
    == IO.bind(Nat, Http.Reply, IO.now(), start =>
      IO.bind(Http.Reply, Http.Reply, answer(Unit{}), reply =>
        Log.timed(asked, start, reply))) : IO(Http.Reply)}

# LAW: with the reply there, one line is written and that reply is the answer
law written_then_handed_on:
  for +asked: Http.Request
  for +start: Nat
  for +end: Nat
  for +reply: Http.Reply
  {Log.written(asked, start, reply, end)
    == IO.bind(Unit, Http.Reply,
      IO.print(Line.line(asked, Log.status(reply), Nat.sub(end, start))),
      _u => IO.pure(Http.Reply, reply)) : IO(Http.Reply)}

# LAW: between the reply and the line, the clock is read
law timed_after:
  for +asked: Http.Request
  for +start: Nat
  for +reply: Http.Reply
  {Log.timed(asked, start, reply)
    == IO.bind(Nat, Http.Reply, IO.now(), end =>
      Log.written(asked, start, reply, end)) : IO(Http.Reply)}

# LAW: the status written is the reply's own
law status_of_reply:
  for +status: U32
  for +headers: List<&2, Http.Header>
  for +body: String
  {Log.status(Http.Reply{status, headers, body}) == status : U32}

# LAW: a torn reply is written as the 500 it is answered as
law status_of_torn:
  for +why: String
  {Log.status(Http.Torn{why}) == 500 : U32}
