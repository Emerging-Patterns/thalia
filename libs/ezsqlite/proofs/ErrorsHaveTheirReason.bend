# proofs of laws/ErrorsHaveTheirReason.bend
import Base
import 0xb8685a1199becb25163d4313eaae360a/src/facts/bools.bend as Bools
import ../src/reply.bend as R
import ../src/rows.bend as Rows
import ../laws/ErrorsHaveTheirReason.bend as Laws

def Laws.busy_is_busy(code, here):
  %Equal.sym(U32, U32.and(code, 255), 5, here) :
    {Rows.reason.of(_, code) == R.Busy{} : R.Reason}
  {==}

def Laws.locked_is_busy(code, here):
  %Equal.sym(U32, U32.and(code, 255), 6, here) :
    {Rows.reason.of(_, code) == R.Busy{} : R.Reason}
  {==}

def Laws.readonly_is_readonly(code, here):
  %Equal.sym(U32, U32.and(code, 255), 8, here) :
    {Rows.reason.of(_, code) == R.ReadOnly{} : R.Reason}
  {==}

def Laws.ioerr_is_io(code, here):
  %Equal.sym(U32, U32.and(code, 255), 10, here) :
    {Rows.reason.of(_, code) == R.Io{} : R.Reason}
  {==}

def Laws.corrupt_is_corrupt(code, here):
  %Equal.sym(U32, U32.and(code, 255), 11, here) :
    {Rows.reason.of(_, code) == R.Corrupt{} : R.Reason}
  {==}

def Laws.notadb_is_corrupt(code, here):
  %Equal.sym(U32, U32.and(code, 255), 26, here) :
    {Rows.reason.of(_, code) == R.Corrupt{} : R.Reason}
  {==}

def Laws.full_is_full(code, here):
  %Equal.sym(U32, U32.and(code, 255), 13, here) :
    {Rows.reason.of(_, code) == R.Full{} : R.Reason}
  {==}

def Laws.constraint_is_broken(code, here):
  %Equal.sym(U32, U32.and(code, 255), 19, here) :
    {Rows.reason.of(_, code) == R.Broken{code} : R.Reason}
  {==}

# whether any of the eight tests holds
def either(
  a: Bool,
  b: Bool,
  c: Bool,
  d: Bool,
  e: Bool,
  f: Bool,
  g: Bool,
  h: Bool
) -> Bool:
  Bool.or(a, Bool.or(b, Bool.or(c, Bool.or(d, Bool.or(e, Bool.or(f,
    Bool.or(g, h)))))))

# the choice of reason, when none of its eight tests holds
def none(
  a: Bool,
  b: Bool,
  c: Bool,
  d: Bool,
  e: Bool,
  f: Bool,
  g: Bool,
  h: Bool,
  +code: U32,
  held: {either(a, b, c, d, e, f, g, h) == False{} : Bool}
) -> {Bool.pick(R.Reason, a, R.Busy{},
    Bool.pick(R.Reason, b, R.Busy{},
    Bool.pick(R.Reason, c, R.ReadOnly{},
    Bool.pick(R.Reason, d, R.Io{},
    Bool.pick(R.Reason, e, R.Corrupt{},
    Bool.pick(R.Reason, f, R.Full{},
    Bool.pick(R.Reason, g, R.Broken{code},
    Bool.pick(R.Reason, h, R.Corrupt{},
    R.Other{}))))))))
    == R.Other{} : R.Reason}:
  match a b c d e f g h:
    case True{} _ _ _ _ _ _ _:
      Empty.absurd({Bool.pick(R.Reason, True{}, R.Busy{}, Bool.pick(R.Reason, b, R.Busy{},
        Bool.pick(R.Reason, c, R.ReadOnly{}, Bool.pick(R.Reason, d, R.Io{}, Bool.pick(R.Reason, e, R.Corrupt{},
        Bool.pick(R.Reason, f, R.Full{}, Bool.pick(R.Reason, g, R.Broken{code},
        Bool.pick(R.Reason, h, R.Corrupt{}, R.Other{}))))))))
          == R.Other{} : R.Reason},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, held)))
    case False{} True{} _ _ _ _ _ _:
      Empty.absurd({Bool.pick(R.Reason, False{}, R.Busy{}, Bool.pick(R.Reason, True{}, R.Busy{},
        Bool.pick(R.Reason, c, R.ReadOnly{}, Bool.pick(R.Reason, d, R.Io{}, Bool.pick(R.Reason, e, R.Corrupt{},
        Bool.pick(R.Reason, f, R.Full{}, Bool.pick(R.Reason, g, R.Broken{code},
        Bool.pick(R.Reason, h, R.Corrupt{}, R.Other{}))))))))
          == R.Other{} : R.Reason},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, held)))
    case False{} False{} True{} _ _ _ _ _:
      Empty.absurd({Bool.pick(R.Reason, False{}, R.Busy{}, Bool.pick(R.Reason, False{}, R.Busy{},
        Bool.pick(R.Reason, True{}, R.ReadOnly{}, Bool.pick(R.Reason, d, R.Io{},
        Bool.pick(R.Reason, e, R.Corrupt{}, Bool.pick(R.Reason, f, R.Full{}, Bool.pick(R.Reason, g, R.Broken{code},
        Bool.pick(R.Reason, h, R.Corrupt{}, R.Other{}))))))))
          == R.Other{} : R.Reason},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, held)))
    case False{} False{} False{} True{} _ _ _ _:
      Empty.absurd({Bool.pick(R.Reason, False{}, R.Busy{}, Bool.pick(R.Reason, False{}, R.Busy{},
        Bool.pick(R.Reason, False{}, R.ReadOnly{}, Bool.pick(R.Reason, True{}, R.Io{},
        Bool.pick(R.Reason, e, R.Corrupt{}, Bool.pick(R.Reason, f, R.Full{}, Bool.pick(R.Reason, g, R.Broken{code},
        Bool.pick(R.Reason, h, R.Corrupt{}, R.Other{}))))))))
          == R.Other{} : R.Reason},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, held)))
    case False{} False{} False{} False{} True{} _ _ _:
      Empty.absurd({Bool.pick(R.Reason, False{}, R.Busy{}, Bool.pick(R.Reason, False{}, R.Busy{},
        Bool.pick(R.Reason, False{}, R.ReadOnly{}, Bool.pick(R.Reason, False{}, R.Io{},
        Bool.pick(R.Reason, True{}, R.Corrupt{}, Bool.pick(R.Reason, f, R.Full{},
        Bool.pick(R.Reason, g, R.Broken{code}, Bool.pick(R.Reason, h, R.Corrupt{}, R.Other{}))))))))
          == R.Other{} : R.Reason},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, held)))
    case False{} False{} False{} False{} False{} True{} _ _:
      Empty.absurd({Bool.pick(R.Reason, False{}, R.Busy{}, Bool.pick(R.Reason, False{}, R.Busy{},
        Bool.pick(R.Reason, False{}, R.ReadOnly{}, Bool.pick(R.Reason, False{}, R.Io{},
        Bool.pick(R.Reason, False{}, R.Corrupt{}, Bool.pick(R.Reason, True{}, R.Full{},
        Bool.pick(R.Reason, g, R.Broken{code}, Bool.pick(R.Reason, h, R.Corrupt{}, R.Other{}))))))))
          == R.Other{} : R.Reason},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, held)))
    case False{} False{} False{} False{} False{} False{} True{} _:
      Empty.absurd({Bool.pick(R.Reason, False{}, R.Busy{}, Bool.pick(R.Reason, False{}, R.Busy{},
        Bool.pick(R.Reason, False{}, R.ReadOnly{}, Bool.pick(R.Reason, False{}, R.Io{},
        Bool.pick(R.Reason, False{}, R.Corrupt{}, Bool.pick(R.Reason, False{}, R.Full{},
        Bool.pick(R.Reason, True{}, R.Broken{code}, Bool.pick(R.Reason, h, R.Corrupt{}, R.Other{}))))))))
          == R.Other{} : R.Reason},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, held)))
    case False{} False{} False{} False{} False{} False{} False{} True{}:
      Empty.absurd({Bool.pick(R.Reason, False{}, R.Busy{}, Bool.pick(R.Reason, False{}, R.Busy{},
        Bool.pick(R.Reason, False{}, R.ReadOnly{}, Bool.pick(R.Reason, False{}, R.Io{},
        Bool.pick(R.Reason, False{}, R.Corrupt{}, Bool.pick(R.Reason, False{}, R.Full{},
        Bool.pick(R.Reason, False{}, R.Broken{code}, Bool.pick(R.Reason, True{}, R.Corrupt{}, R.Other{}))))))))
          == R.Other{} : R.Reason},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, held)))
    case False{} False{} False{} False{} False{} False{} False{} False{}:
      {==}

def Laws.the_rest_is_other(code, unnamed):
  none(U32.is_eq(U32.and(code, 255), 5),
    U32.is_eq(U32.and(code, 255), 6),
    U32.is_eq(U32.and(code, 255), 8),
    U32.is_eq(U32.and(code, 255), 10),
    U32.is_eq(U32.and(code, 255), 11),
    U32.is_eq(U32.and(code, 255), 13),
    U32.is_eq(U32.and(code, 255), 19),
    U32.is_eq(U32.and(code, 255), 26),
    code, unnamed)

def Laws.status_by_reason(_why):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))))

def Laws.stop_keeps_status(_status, _at, _why):
  {==}
