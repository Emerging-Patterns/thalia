# Whether what was read is a refusal.
import Base
import 0x0dcd635e47a96b010e60ca265118e226/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
