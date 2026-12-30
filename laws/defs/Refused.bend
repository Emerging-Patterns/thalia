# Whether what was read is a refusal.
import Base
import 0xf2249e85429247ed5ea66270cb7c6b66/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
