# Several queries stop at the first that is refused: `then` gives a value to
# what comes next, and passes a refusal on as it is, without that. `reading`
# does the same with an end that needs no IO. What was refused can be told: by a
# busy database, a constraint, the step itself, no room, a database that can't
# be written, a failing disk, a damaged file, a closed database, or anything
# else, one of these and no other. A step stops with a status, a place and a
# message, and what is answered of a step is made by the app: of a value, or of
# those three. Only a stop's own are told. Whatever else is refused is answered
# "the database refused", by its reason alone, and its `why` is logged once; a
# stop is not logged.
import Base
import ../src/reply.bend as R

# what is told of a refusal: busy, a constraint, the step's own, full,
# read-only, an I/O error, corrupt, closed
def told(+refusal: R.Refusal) -> List<&2, Bool>:
  [R.is_busy(refusal), R.is_constraint(refusal), R.is_own(refusal),
    R.is_full(refusal), R.is_readonly(refusal), R.is_io(refusal),
    R.is_corrupt(refusal), R.is_closed(refusal)]

# whether a reason is a `stop`'s
def stops(reason: R.Reason) -> Bool:
  match reason:
    case R.Told{_, _}:
      True{}
    case _:
      False{}

# LAW: after a value the next one runs, on that value
law value_goes_on:
  for -A: Data
  for -B: Data
  for value: A
  for go: A -> IO(R.Reply(B))
  {R.then(A, B, IO.pure(R.Reply(A), Done{value}), go) == go(value)
    : IO(R.Reply(B))}

# LAW: after a refusal it doesn't, and the refusal stands
law refusal_stops:
  for -A: Data
  for -B: Data
  for refusal: R.Refusal
  for go: A -> IO(R.Reply(B))
  {R.then(A, B, IO.pure(R.Reply(A), Fail{refusal}), go)
    == IO.pure(R.Reply(B), Fail{refusal}) : IO(R.Reply(B))}

# LAW: an answer that is read on is what is read of its value
law value_is_read:
  for -A: Data
  for -B: Data
  for value: A
  for read: A -> R.Reply(B)
  {R.reading(A, B, IO.pure(R.Reply(A), Done{value}), read)
    == IO.pure(R.Reply(B), read(value)) : IO(R.Reply(B))}

# LAW: unless there is none
law refusal_is_not:
  for -A: Data
  for -B: Data
  for refusal: R.Refusal
  for read: A -> R.Reply(B)
  {R.reading(A, B, IO.pure(R.Reply(A), Fail{refusal}), read)
    == IO.pure(R.Reply(B), Fail{refusal}) : IO(R.Reply(B))}

# LAW: what a step refuses with is its own, and says what it said
law own_is_told:
  for -A: Data
  for why: String
  {R.refuse(A, why) == Fail{R.Refusal{R.Own{}, why}} : R.Reply(A)}

# LAW: each reason is told from the others
law reasons_differ:
  for +why: String
  ({told(R.Refusal{R.Busy{}, why})
      == [True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]
      : List<&2, Bool>}
    & {told(R.Refusal{R.Broken{275}, why})
      == [False{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}]
      : List<&2, Bool>}
    & {told(R.Refusal{R.Own{}, why})
      == [False{}, False{}, True{}, False{}, False{}, False{}, False{}, False{}]
      : List<&2, Bool>}
    & {told(R.Refusal{R.Full{}, why})
      == [False{}, False{}, False{}, True{}, False{}, False{}, False{}, False{}]
      : List<&2, Bool>}
    & {told(R.Refusal{R.ReadOnly{}, why})
      == [False{}, False{}, False{}, False{}, True{}, False{}, False{}, False{}]
      : List<&2, Bool>}
    & {told(R.Refusal{R.Io{}, why})
      == [False{}, False{}, False{}, False{}, False{}, True{}, False{}, False{}]
      : List<&2, Bool>}
    & {told(R.Refusal{R.Corrupt{}, why})
      == [False{}, False{}, False{}, False{}, False{}, False{}, True{}, False{}]
      : List<&2, Bool>}
    & {told(R.Refusal{R.Closed{}, why})
      == [False{}, False{}, False{}, False{}, False{}, False{}, False{}, True{}]
      : List<&2, Bool>}
    & {told(R.Refusal{R.Other{}, why})
      == [False{}, False{}, False{}, False{}, False{}, False{},
        False{}, False{}]
      : List<&2, Bool>})

# LAW: a stop is the step's own no, and told from the rest as one
law stop_is_own:
  for +status: U32
  for +at: List<&2, String>
  for +why: String
  {told(R.Refusal{R.Told{status, at}, why})
    == [False{}, False{}, True{}, False{}, False{}, False{}, False{}, False{}]
    : List<&2, Bool>}

# LAW: a step that stops is refused with what it was given
law stop_refuses:
  for -A: Data
  for status: U32
  for at: List<&2, String>
  for msg: String
  {R.stop(A, status, at, msg)
    == IO.pure(R.Reply(A), Fail{R.Refusal{R.Told{status, at}, msg}})
    : IO(R.Reply(A))}

# LAW: the answer of a value is `ok` of it, and nothing is logged
law value_is_answered:
  for -A: Data
  for -R: Data
  for value: A
  for log: String -> IO(Unit)
  for ok: A -> R
  for no: U32 -> List<&2, String> -> String -> R
  {R.answer(A, R, IO.pure(R.Reply(A), Done{value}), log, ok, no)
    == IO.pure(R, ok(value)) : IO(R)}

# LAW: a stop is answered with its own status, place and message, and is not
# logged
law stop_is_answered:
  for -A: Data
  for -R: Data
  for status: U32
  for at: List<&2, String>
  for msg: String
  for log: String -> IO(Unit)
  for ok: A -> R
  for no: U32 -> List<&2, String> -> String -> R
  {R.answer(A, R, R.stop(A, status, at, msg), log, ok, no)
    == IO.pure(R, no(status, at, msg)) : IO(R)}

# LAW: whatever else is refused is logged once and answered by its reason alone:
# the reply has nothing of `why` in it
law fault_is_logged_and_not_told:
  for -A: Data
  for -R: Data
  for reason: R.Reason
  for +why: String
  for log: String -> IO(Unit)
  for ok: A -> R
  for no: U32 -> List<&2, String> -> String -> R
  for +fault: {stops(reason) == False{} : Bool}
  {R.answer(A, R, IO.pure(R.Reply(A), Fail{R.Refusal{reason, why}}), log, ok, no)
    == IO.bind(Unit, R, log(why), _u =>
      IO.pure(R, no(R.status(R.Refusal{reason, ""}), [],
        "the database refused")))
    : IO(R)}

# LAW: and says what it says
law why_is_said:
  for reason: R.Reason
  for why: String
  {R.why(R.Refusal{reason, why}) == why : String}
