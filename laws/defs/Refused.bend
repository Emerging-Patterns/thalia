# Whether what was read is a refusal.
import Base
import 0x543a8e04acb15acf46b0628ce1e80576/src/check.bend as Check

# whether something is wrong with what was read
def is_wrong(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      False{}
    case Check.Wrong{_}:
      True{}
