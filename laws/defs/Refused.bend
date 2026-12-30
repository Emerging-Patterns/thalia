# Whether what was read is a refusal.
import Base
import 0xa3bd90e7b67e3adaedd3d8710b548541/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
