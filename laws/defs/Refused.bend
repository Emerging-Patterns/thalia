# Whether what was read is a refusal.
import Base
import 0x570a2b3e4c53a47b8b747b5c4c13d16f/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
