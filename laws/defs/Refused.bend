# Whether what was read is a refusal.
import Base
import 0xe874da84a0dd8fc9b3f85409223eca65/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
