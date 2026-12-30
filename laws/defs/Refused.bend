# Whether what was read is a refusal.
import Base
import 0xef223930550869011c2beec7301a3081/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
