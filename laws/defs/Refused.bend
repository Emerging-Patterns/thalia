# Whether what was read is a refusal.
import Base
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
