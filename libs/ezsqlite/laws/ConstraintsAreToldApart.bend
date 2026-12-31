# A broken constraint is told by SQLite's extended number: UNIQUE (2067),
# PRIMARY KEY (1555) and a rowid (2579) are a value that isn't the only one of
# its kind, FOREIGN KEY is 787, and NOT NULL (1299), CHECK (275) and every other
# are neither. All of them are constraints. `on_unique` and `on_foreign` make a
# `stop` of the refusal they are for, and change nothing else: a value and every
# other refusal are as the step gave them. A refusal stays a refusal, so what a
# step wrote is not kept. That these are SQLite's numbers, and that a database
# opened with SQLITE_OPEN_EXRESCODE gives them, is trusted (sqlite3.h) and
# tested (tests/reasons.bend's programs).
import Base
import ../src/reply.bend as R
import ../src/rows.bend as Rows
import ./defs/World.bend as W

# whether a number is one of a value that isn't the only one
def unique(+code: U32) -> Bool:
  Bool.or(U32.is_eq(code, 2067),
    Bool.or(U32.is_eq(code, 1555), U32.is_eq(code, 2579)))

# LAW: the numbers, as they come from SQLite
law numbers:
  for +why: String
  ({Rows.reason(2067) == R.Broken{2067} : R.Reason}
    & {R.is_unique(R.Refusal{Rows.reason(2067), why}) == True{} : Bool}
    & {R.is_unique(R.Refusal{Rows.reason(1555), why}) == True{} : Bool}
    & {R.is_unique(R.Refusal{Rows.reason(2579), why}) == True{} : Bool}
    & {R.is_foreign(R.Refusal{Rows.reason(787), why}) == True{} : Bool}
    & {R.is_unique(R.Refusal{Rows.reason(787), why}) == False{} : Bool}
    & {R.is_unique(R.Refusal{Rows.reason(1299), why}) == False{} : Bool}
    & {R.is_foreign(R.Refusal{Rows.reason(1299), why}) == False{} : Bool}
    & {R.is_unique(R.Refusal{Rows.reason(275), why}) == False{} : Bool}
    & {R.is_foreign(R.Refusal{Rows.reason(275), why}) == False{} : Bool})

# LAW: of the constraints, the unique ones are those three
law unique_ones:
  for +code: U32
  for +why: String
  {R.is_unique(R.Refusal{R.Broken{code}, why}) == unique(code) : Bool}

# LAW: a foreign key is 787
law foreign_ones:
  for +code: U32
  for +why: String
  {R.is_foreign(R.Refusal{R.Broken{code}, why}) == U32.is_eq(code, 787) : Bool}

# LAW: each of them is a constraint
law all_constraints:
  for +code: U32
  for +why: String
  {R.is_constraint(R.Refusal{R.Broken{code}, why}) == True{} : Bool}

# LAW: a value is as the step gave it
law unique_passes_a_value:
  for -A: Data
  for value: A
  for status: U32
  for at: List<&2, String>
  for msg: String
  {R.on_unique(A, IO.pure(R.Reply(A), Done{value}), status, at, msg)
    == IO.pure(R.Reply(A), Done{value}) : IO(R.Reply(A))}

# LAW: and by the other
law foreign_passes_a_value:
  for -A: Data
  for value: A
  for status: U32
  for at: List<&2, String>
  for msg: String
  {R.on_foreign(A, IO.pure(R.Reply(A), Done{value}), status, at, msg)
    == IO.pure(R.Reply(A), Done{value}) : IO(R.Reply(A))}

# LAW: a value that isn't the only one is a stop
law unique_is_stopped:
  for -A: Data
  for +refusal: R.Refusal
  for status: U32
  for at: List<&2, String>
  for msg: String
  for +hit: {R.is_unique(refusal) == True{} : Bool}
  {R.on_unique(A, IO.pure(R.Reply(A), Fail{refusal}), status, at, msg)
    == R.stop(A, status, at, msg) : IO(R.Reply(A))}

# LAW: any other refusal is as it was
law unique_leaves_the_rest:
  for -A: Data
  for +refusal: R.Refusal
  for status: U32
  for at: List<&2, String>
  for msg: String
  for +other: {R.is_unique(refusal) == False{} : Bool}
  {R.on_unique(A, IO.pure(R.Reply(A), Fail{refusal}), status, at, msg)
    == IO.pure(R.Reply(A), Fail{refusal}) : IO(R.Reply(A))}

# LAW: a foreign key is a stop
law foreign_is_stopped:
  for -A: Data
  for +refusal: R.Refusal
  for status: U32
  for at: List<&2, String>
  for msg: String
  for +hit: {R.is_foreign(refusal) == True{} : Bool}
  {R.on_foreign(A, IO.pure(R.Reply(A), Fail{refusal}), status, at, msg)
    == R.stop(A, status, at, msg) : IO(R.Reply(A))}

# LAW: any other refusal is as it was
law foreign_leaves_the_rest:
  for -A: Data
  for +refusal: R.Refusal
  for status: U32
  for at: List<&2, String>
  for msg: String
  for +other: {R.is_foreign(refusal) == False{} : Bool}
  {R.on_foreign(A, IO.pure(R.Reply(A), Fail{refusal}), status, at, msg)
    == IO.pure(R.Reply(A), Fail{refusal}) : IO(R.Reply(A))}

# what a step left and answered, as `on_unique` makes it
def unique_did(
  -A: Data,
  did: String & R.Reply(A),
  status: U32,
  at: List<&2, String>,
  msg: String
) -> String & R.Reply(A):
  (after, got) = did
  (after, R.stopped_on(A, got, refusal => R.is_unique(refusal), status, at, msg))

# what a step left and answered, as `on_foreign` makes it
def foreign_did(
  -A: Data,
  did: String & R.Reply(A),
  status: U32,
  at: List<&2, String>,
  msg: String
) -> String & R.Reply(A):
  (after, got) = did
  (after, R.stopped_on(A, got, refusal => R.is_foreign(refusal), status, at, msg))

# LAW: a step refused for a value that was taken leaves the database as it was, with the helper
# around what it says as without it
law unique_is_undone:
  for -A: Data
  for +tries: Nat
  for +writes: Bool
  for step: W.Does(A)
  for +kept: String
  for +after: String
  for +refusal: R.Refusal
  for +status: U32
  for +at: List<&2, String>
  for +msg: String
  for +later: List<&2, W.Turn>
  for +did: {step(kept) == (after, Fail{refusal}) : String & R.Reply(A)}
  {W.run(A, tries, writes,
      content => unique_did(A, step(content), status, at, msg),
      W.World{kept, None{}, W.Goes{} <> later})
    == (W.World{kept, None{}, later},
      Fail{R.as_stop(R.is_unique(refusal), refusal, status, at, msg)})
    : W.World & R.Reply(A)}

# LAW: a step refused for a foreign key leaves the database as it was, with the helper
# around what it says as without it
law foreign_is_undone:
  for -A: Data
  for +tries: Nat
  for +writes: Bool
  for step: W.Does(A)
  for +kept: String
  for +after: String
  for +refusal: R.Refusal
  for +status: U32
  for +at: List<&2, String>
  for +msg: String
  for +later: List<&2, W.Turn>
  for +did: {step(kept) == (after, Fail{refusal}) : String & R.Reply(A)}
  {W.run(A, tries, writes,
      content => foreign_did(A, step(content), status, at, msg),
      W.World{kept, None{}, W.Goes{} <> later})
    == (W.World{kept, None{}, later},
      Fail{R.as_stop(R.is_foreign(refusal), refusal, status, at, msg)})
    : W.World & R.Reply(A)}
