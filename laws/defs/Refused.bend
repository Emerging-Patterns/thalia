# Whether what was read is a refusal.
import Base
import 0x8251f5c9ac308ff142b1b7a93a0d70ef/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
