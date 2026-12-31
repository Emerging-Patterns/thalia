# Whether what was read is a refusal.
import Base
import 0xc5e55043351cdf0f8efa120da1a9b207/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
