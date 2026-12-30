# Whether what was read is a refusal.
import Base
import 0xe9b7465edfaa143a0e965c385e8ee0b1/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
