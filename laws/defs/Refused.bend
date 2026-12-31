# Whether what was read is a refusal.
import Base
import 0xaa99869ba421a12e3a77725fd6c81dfd/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
