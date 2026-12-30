# Whether what was read is a refusal.
import Base
import 0xb06a19d9062fe92fc63425765ec216e8/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
