# A handler of several steps stops at the first that refuses: `then` gives a
# step's value to the next one, and passes a refusal on as it is, without the
# next step. `reading` does the same with a last step that only reads.
import Base
import ../main.bend as T

# LAW: after a value the next step runs, on that value
law value_goes_on:
  for -A: Data
  for -B: Data
  for value: A
  for go: A -> IO(T.Reply<B>)
  {T.then(A, B, IO.pure(T.Reply<A>, T.Ok{value}), go) == go(value)
    : IO(T.Reply<B>)}

# LAW: after a refusal it doesn't, and the refusal stands
law refusal_stops:
  for -A: Data
  for -B: Data
  for status: U32
  for why: String
  for go: A -> IO(T.Reply<B>)
  {T.then(A, B, IO.pure(T.Reply<A>, T.No{status, why}), go)
    == IO.pure(T.Reply<B>, T.No{status, why}) : IO(T.Reply<B>)}

# LAW: an answer that is read on is what is read of its value
law value_is_read:
  for -A: Data
  for -B: Data
  for value: A
  for read: A -> T.Reply<B>
  {T.reading(A, B, IO.pure(T.Reply<A>, T.Ok{value}), read)
    == IO.pure(T.Reply<B>, read(value)) : IO(T.Reply<B>)}

# LAW: unless there is none
law refusal_is_not:
  for -A: Data
  for -B: Data
  for status: U32
  for why: String
  for read: A -> T.Reply<B>
  {T.reading(A, B, IO.pure(T.Reply<A>, T.No{status, why}), read)
    == IO.pure(T.Reply<B>, T.No{status, why}) : IO(T.Reply<B>)}
