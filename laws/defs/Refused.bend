# Whether what was read is a refusal.
import Base
import 0x4cb0e0d8185444cac9db14c5c6183289/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
