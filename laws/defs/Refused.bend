# Whether what was read is a refusal.
import Base
import 0xcf2bebc73fe4bfb1b4ac1499c92cd7ef/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
