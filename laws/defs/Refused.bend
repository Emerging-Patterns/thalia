# Whether what was read is a refusal.
import Base
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
