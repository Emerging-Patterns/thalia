# Whether what was read is a refusal.
import Base
import 0xa5eaec504cd447176f851ca0655556f6/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
