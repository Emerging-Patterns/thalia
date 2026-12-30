# Whether what was read is a refusal.
import Base
import 0x9d15f772359c4652b91b37697341b27f/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
