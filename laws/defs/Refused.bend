# Whether what was read is a refusal.
import Base
import 0x2fe213fc28ca43d961ca4769e2026d80/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
