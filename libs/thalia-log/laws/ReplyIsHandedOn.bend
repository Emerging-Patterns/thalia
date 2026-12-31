# What answers a request is asked once, and its reply is handed on as it is.
# After it is there, one line is written for the request, with the reply's
# status, 500 for a reply that is torn, as ezhttp's server answers one, and
# with the milliseconds from before it was asked to after. The laws hold for
# any writer of the line. That main.bend gives the plugin ezhttp's `log.out`,
# and that the clock does what Base says of it, is not proved.
import Base
import ezhttp@0.53.0.0/src/http.bend as Http
import ../src/step.bend as Step
import ../src/line.bend as Line

# LAW: the plugin reads the clock, asks, reads it again, writes and hands on
law asked_once:
  for write: String -> IO(Unit)
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  {Step.requests.by(write)(asked)(answer)
    == IO.bind(Nat, Http.Reply, IO.now(), start =>
      IO.bind(Http.Reply, Http.Reply, answer(Unit{}), reply =>
        Step.timed(write, asked, start, reply))) : IO(Http.Reply)}

# LAW: with the reply there, one line is written and that reply is the answer
law written_then_handed_on:
  for write: String -> IO(Unit)
  for +asked: Http.Request
  for +start: Nat
  for +end: Nat
  for +reply: Http.Reply
  {Step.written(write, asked, start, reply, end)
    == IO.bind(Unit, Http.Reply,
      write(Line.line(asked, Step.status(reply), Nat.sub(end, start))),
      _u => IO.pure(Http.Reply, reply)) : IO(Http.Reply)}

# LAW: between the reply and the line, the clock is read
law timed_after:
  for write: String -> IO(Unit)
  for +asked: Http.Request
  for +start: Nat
  for +reply: Http.Reply
  {Step.timed(write, asked, start, reply)
    == IO.bind(Nat, Http.Reply, IO.now(), end =>
      Step.written(write, asked, start, reply, end)) : IO(Http.Reply)}

# LAW: the status written is the reply's own
law status_of_reply:
  for +status: U32
  for +headers: List<&2, Http.Header>
  for +body: String
  {Step.status(Http.Reply{status, headers, body}) == status : U32}

# LAW: a torn reply is written as the 500 it is answered as
law status_of_torn:
  for +why: String
  {Step.status(Http.Torn{why}) == 500 : U32}
