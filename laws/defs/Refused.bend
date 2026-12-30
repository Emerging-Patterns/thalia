# Whether what was read is a refusal.
import Base
import 0x2f0d9fb12e5b8a016c645f51d5348a62/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
