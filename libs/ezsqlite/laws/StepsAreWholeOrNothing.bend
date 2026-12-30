# A step's work is kept whole when it was to write and answered `Ok`, and COMMIT
# went through. In every other case nothing of it is kept: it refused, it was
# only to read, COMMIT failed, or it never began. It never works outside of a
# transaction. While another program is writing it is tried again, as often as
# it was said, and starts from what that program left.
#
# This holds for every content of a database, every step (any function from a
# content to a content and an answer) and whatever happens later. The code is
# src/step.bend's own, run in the world of laws/defs/World.bend. That SQLite's
# BEGIN IMMEDIATE, COMMIT and ROLLBACK are as they are there is trusted; that a
# program killed at any moment leaves the content before or after is SQLite's
# too, and tested (tests/).
import Base
import ../src/reply.bend as R
import ./defs/World.bend as W

# LAW: a step that answers keeps what it did
law answered_is_kept:
  for -A: Data
  for +tries: Nat
  for step: W.Does(A)
  for +kept: String
  for +after: String
  for +value: A
  for +later: List<&2, W.Turn>
  for +did: {step(kept) == (after, Done{value}) : String & R.Reply(A)}
  {W.run(A, tries, True{}, step,
      W.World{kept, None{}, W.Goes{} <> W.Goes{} <> later})
    == (W.World{after, None{}, later}, Done{value}) : W.World & R.Reply(A)}

# LAW: one that refuses leaves the database as it was, whatever it did before
law refused_is_undone:
  for -A: Data
  for +tries: Nat
  for +writes: Bool
  for step: W.Does(A)
  for +kept: String
  for +after: String
  for +refusal: R.Refusal
  for +later: List<&2, W.Turn>
  for +did: {step(kept) == (after, Fail{refusal}) : String & R.Reply(A)}
  {W.run(A, tries, writes, step, W.World{kept, None{}, W.Goes{} <> later})
    == (W.World{kept, None{}, later}, Fail{refusal})
    : W.World & R.Reply(A)}

# LAW: one that is only to read does too, whatever it answers
law read_is_undone:
  for -A: Data
  for +tries: Nat
  for step: W.Does(A)
  for +kept: String
  for +after: String
  for +reply: R.Reply(A)
  for +later: List<&2, W.Turn>
  for +did: {step(kept) == (after, reply) : String & R.Reply(A)}
  {W.run(A, tries, False{}, step, W.World{kept, None{}, W.Goes{} <> later})
    == (W.World{kept, None{}, later}, reply) : W.World & R.Reply(A)}

# LAW: when COMMIT fails, for whatever reason, nothing is kept, and the answer
# says so
law uncommitted_is_undone:
  for -A: Data
  for +tries: Nat
  for step: W.Does(A)
  for +kept: String
  for +after: String
  for +value: A
  for +why: R.Refusal
  for +later: List<&2, W.Turn>
  for +did: {step(kept) == (after, Done{value}) : String & R.Reply(A)}
  {W.run(A, tries, True{}, step,
      W.World{kept, None{}, W.Goes{} <> W.Breaks{why} <> later})
    == (W.World{kept, None{}, later}, Fail{why})
    : W.World & R.Reply(A)}

# LAW: while another program writes, the step waits and is tried again, on what
# that program left
law busy_is_waited_for:
  for -A: Data
  for +tries: Nat
  for +writes: Bool
  for step: W.Does(A)
  for +kept: String
  for +now: String
  for +later: List<&2, W.Turn>
  {W.run(A, 1n+tries, writes, step,
      W.World{kept, None{}, W.Others{now} <> later})
    == W.run(A, tries, writes, step, W.World{now, None{}, later})
    : W.World & R.Reply(A)}

# LAW: with no try left it is refused, and did nothing
law wait_ends:
  for -A: Data
  for +writes: Bool
  for step: W.Does(A)
  for +kept: String
  for +now: String
  for +later: List<&2, W.Turn>
  {W.run(A, 0n, writes, step, W.World{kept, None{}, W.Others{now} <> later})
    == (W.World{now, None{}, later},
      Fail{R.Refusal{R.Busy{}, "the database is busy"}})
    : W.World & R.Reply(A)}

# LAW: a step that can't begin, for any other reason, does nothing
law unbegun_is_not_done:
  for -A: Data
  for +tries: Nat
  for +writes: Bool
  for step: W.Does(A)
  for +kept: String
  for +why: R.Refusal
  for +later: List<&2, W.Turn>
  for +other: {R.is_busy(why) == False{} : Bool}
  {W.run(A, tries, writes, step, W.World{kept, None{}, W.Breaks{why} <> later})
    == (W.World{kept, None{}, later}, Fail{why})
    : W.World & R.Reply(A)}
