# Whether what was read is a refusal.
import Base
import 0x276b74d347d4e60f7ff43bd063cd8cf0/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
