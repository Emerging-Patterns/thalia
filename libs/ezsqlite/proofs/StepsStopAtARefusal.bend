# proofs of laws/StepsStopAtARefusal.bend
import Base
import 0x378b2040883422522511f5be27114c6b/src/facts/bools.bend as Bools
import ../src/reply.bend as R
import ../laws/StepsStopAtARefusal.bend as Laws

def Laws.value_goes_on(_A, _B, _value, _go):
  {==}

def Laws.refusal_stops(_A, _B, _refusal, _go):
  {==}

def Laws.value_is_read(_A, _B, _value, _read):
  {==}

def Laws.refusal_is_not(_A, _B, _refusal, _read):
  {==}

def Laws.own_is_told(_A, _why):
  {==}

def Laws.reasons_differ(_why):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))))

def Laws.why_is_said(_reason, _why):
  {==}

def Laws.stop_is_own(_status, _at, _why):
  {==}

def Laws.stop_refuses(_A, _status, _at, _msg):
  {==}

def Laws.value_is_answered(_A, _R, _value, _log, _ok, _no):
  {==}

def Laws.stop_is_answered(_A, _R, _status, _at, _msg, _log, _ok, _no):
  {==}

def Laws.fault_is_logged_and_not_told(_A, _R, reason, why, log, ok, no, fault):
  match reason:
    case R.Told{_, _}:
      Empty.absurd({R.answer(_A, _R,
          IO.pure(R.Reply(_A), Fail{R.Refusal{reason, why}}), log, ok, no)
        == IO.bind(Unit, _R, log(why), _u =>
          IO.pure(_R, no(R.status(R.Refusal{reason, ""}), [],
            "the database refused")))
        : IO(_R)}, Bools.impossible(Equal.sym(Bool, True{}, False{}, fault)))
    case R.Busy{}:
      {==}
    case R.Broken{_}:
      {==}
    case R.Own{}:
      {==}
    case R.Full{}:
      {==}
    case R.ReadOnly{}:
      {==}
    case R.Io{}:
      {==}
    case R.Corrupt{}:
      {==}
    case R.Closed{}:
      {==}
    case R.Other{}:
      {==}
