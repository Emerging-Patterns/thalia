# Whether what was read is a refusal.
import Base
import 0x722da0b4f85a11a943a2858c26a6fa93/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
