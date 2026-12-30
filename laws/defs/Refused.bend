# Whether what was read is a refusal.
import Base
import 0x84a347f33b0252d59c1241bc8bb63664/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
