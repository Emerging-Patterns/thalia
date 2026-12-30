# Whether what was read is a refusal.
import Base
import 0x9000fd9d37549081c57d5c41e5f2a061/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
