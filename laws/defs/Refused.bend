# Whether what was read is a refusal.
import Base
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
