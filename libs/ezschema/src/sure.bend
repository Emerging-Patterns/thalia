# Shapes that every value of their type fits. The type of such a shape's values
# says all that would be checked of them: it has no bounds, no names and no
# digits. What is written of one needn't be read again to know that it fits.
import Base
import ./shape.bend as S
import ./declared.bend as Declared

# whether no value of a shape is written as null. An `any` may be, and so are
# an `object()` that is none and a number whose digits are none
def never_null(shape: S.Shape) -> Bool:
  match shape:
    case S.Any{}:
      False{}
    case S.Obj{}:
      False{}
    case S.Dec{}:
      False{}
    case S.Opt{_}:
      False{}
    case S.Named{_, of}:
      never_null(of)
    case S.Strict{of}:
      never_null(of)
    case S.Row{_, _, _, _, rest}:
      never_null(rest)
    case _:
      True{}

# whether a field may be of this shape: when it may be missing, a null in it
# would be read as none
def tells(presence: S.Presence, shape: S.Shape) -> Bool:
  match presence:
    case S.Optional{}:
      never_null(shape)
    case _:
      True{}

# whether a whole number may be any there is
def unbounded(low: U32, high: Maybe<&2, U32>) -> Bool:
  match high:
    case None{}:
      U32.is_zero(low)
    case Some{_}:
      False{}

# whether every value of a shape's type fits it, and has a JSON of its own
def free(shape: S.Shape) -> Bool:
  match shape:
    case S.Str{}:
      True{}
    case S.Flag{}:
      True{}
    case S.Any{}:
      True{}
    case S.End{}:
      True{}
    case S.Whole{low, high}:
      unbounded(low, high)
    case S.Many{of}:
      free(of)
    case S.Named{_, of}:
      free(of)
    case S.Strict{of}:
      free(of)
    case S.Opt{+of}:
      Bool.and(never_null(of), free(of))
    case S.Row{_, _, presence, +of, rest}:
      Bool.and(Bool.and(tells(presence, of), free(of)), free(rest))
    case _:
      False{}

# whether whatever is written of a shape's values is read back as them: it is
# declared right too
def sure(+shape: S.Shape) -> Bool:
  Bool.and(Declared.proper(shape), free(shape))
