# What a null sent in a field is held against.
import Base
import ../../src/shape.bend as S
import ../../src/check.bend as Check

# what a field that may be left out reads, by what a needed one does of the same
def sent(-A: Data, got: Check.Read<A>) -> Check.Read<Maybe<&2, A>>:
  match got:
    case Check.Good{value}:
      Check.Good{Some{value}}
    case Check.Wrong{errors}:
      Check.Wrong{errors}

# whether a shape takes a null as a value
def takes(shape: S.Shape) -> Bool:
  match shape:
    case S.Opt{_}:
      True{}
    case S.Any{}:
      True{}
    case S.Named{_, of}:
      takes(of)
    case S.Strict{of}:
      takes(of)
    case _:
      False{}

# whether something is told, and no value read
def refused(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Wrong{Con{_, _}}:
      True{}
    case _:
      False{}
