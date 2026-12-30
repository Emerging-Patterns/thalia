# Whether what was read is a refusal.
import Base
import 0x6de282ceca762e206192ee95ad2d83f1/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
