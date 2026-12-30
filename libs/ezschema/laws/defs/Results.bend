# What is asked of what `read` gives.
import Base
import ../../src/facts/defs/reads.bend as Reads
import ../../src/facts/defs/values.bend as Values
import ../../src/shape.bend as S
import ../../main.bend as E

# whether a value fits its shape, or something is told when there is none
def fits_or_told(+shape: S.Shape, got: E.Read(S.Of(shape))) -> Bool:
  match got:
    case Done{value}:
      Values.fit(shape, [value])
    case Fail{errors}:
      Reads.told(errors)
