# proofs of laws/ConstraintsAreToldApart.bend
import Base
import ../src/reply.bend as R
import ../src/rows.bend as Rows
import ../laws/ConstraintsAreToldApart.bend as Laws
import ../laws/StepsAreWholeOrNothing.bend as Whole
import ./StepsAreWholeOrNothing.bend as PWhole

def Laws.numbers(_why):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))))

def Laws.unique_ones(_code, _why):
  {==}

def Laws.foreign_ones(_code, _why):
  {==}

def Laws.all_constraints(_code, _why):
  {==}

def Laws.unique_passes_a_value(_A, value, status, at, msg):
  {==}

def Laws.foreign_passes_a_value(_A, value, status, at, msg):
  {==}

def Laws.unique_is_stopped(_A, refusal, status, at, msg, hit):
  %Equal.sym(Bool, R.is_unique(refusal), True{}, hit) :
    {IO.pure(R.Reply(_A), Fail{R.as_stop(_, refusal, status, at, msg)})
      == R.stop(_A, status, at, msg) : IO(R.Reply(_A))}
  {==}

def Laws.unique_leaves_the_rest(_A, refusal, status, at, msg, other):
  %Equal.sym(Bool, R.is_unique(refusal), False{}, other) :
    {IO.pure(R.Reply(_A), Fail{R.as_stop(_, refusal, status, at, msg)})
      == IO.pure(R.Reply(_A), Fail{refusal}) : IO(R.Reply(_A))}
  {==}

def Laws.foreign_is_stopped(_A, refusal, status, at, msg, hit):
  %Equal.sym(Bool, R.is_foreign(refusal), True{}, hit) :
    {IO.pure(R.Reply(_A), Fail{R.as_stop(_, refusal, status, at, msg)})
      == R.stop(_A, status, at, msg) : IO(R.Reply(_A))}
  {==}

def Laws.foreign_leaves_the_rest(_A, refusal, status, at, msg, other):
  %Equal.sym(Bool, R.is_foreign(refusal), False{}, other) :
    {IO.pure(R.Reply(_A), Fail{R.as_stop(_, refusal, status, at, msg)})
      == IO.pure(R.Reply(_A), Fail{refusal}) : IO(R.Reply(_A))}
  {==}


def Laws.unique_is_undone(
  A,
  tries,
  writes,
  step,
  kept,
  after,
  refusal,
  status,
  at,
  msg,
  later,
  did
):
  Whole.refused_is_undone(A, tries, writes,
    content => Laws.unique_did(A, step(content), status, at, msg), kept, after,
    R.as_stop(R.is_unique(refusal), refusal, status, at, msg), later,
    Equal.cong(String & R.Reply(A), String & R.Reply(A),
      done => Laws.unique_did(A, done, status, at, msg), step(kept),
      (after, Fail{refusal}), did))

def Laws.foreign_is_undone(
  A,
  tries,
  writes,
  step,
  kept,
  after,
  refusal,
  status,
  at,
  msg,
  later,
  did
):
  Whole.refused_is_undone(A, tries, writes,
    content => Laws.foreign_did(A, step(content), status, at, msg), kept, after,
    R.as_stop(R.is_foreign(refusal), refusal, status, at, msg), later,
    Equal.cong(String & R.Reply(A), String & R.Reply(A),
      done => Laws.foreign_did(A, done, status, at, msg), step(kept),
      (after, Fail{refusal}), did))
