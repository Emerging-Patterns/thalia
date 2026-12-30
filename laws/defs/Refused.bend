# Whether what was read is a refusal.
import Base
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
