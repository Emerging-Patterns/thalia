# Whether what was read is a refusal.
import Base
import 0xe9c43d0e3d9fd16ce096f237615f4605/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
