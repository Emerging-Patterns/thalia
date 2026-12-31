# Whether what was read is a refusal.
import Base
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
