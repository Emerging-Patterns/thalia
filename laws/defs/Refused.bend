# Whether what was read is a refusal.
import Base
import 0xf2813cbf79f23bf6d1714f467a8da20b/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
