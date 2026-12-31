# Whether a shape is declared right: no record in it has two fields of one name.
import Base
import ./shape.bend as S

# whether a list has a text
def has(+name: String, names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      False{}
    case Con{other, more}:
      Bool.or(String.eq(name, other), has(name, more))

# whether no text of a list comes twice
def distinct(names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      True{}
    case Con{+name, +more}:
      Bool.and(Bool.not(has(name, more)), distinct(more))

# the names of a record's fields
def names(shape: S.Shape) -> List<&2, String>:
  match shape:
    case S.Row{name, _, _, _, rest}:
      name <> names(rest)
    case _:
      Nil{}

# whether this is a record, as `record` makes one
def is_record(shape: S.Shape) -> Bool:
  match shape:
    case S.End{}:
      True{}
    case S.Row{_, _, _, _, _}:
      True{}
    case _:
      False{}

# whether the fields of every record in a shape have different names
def proper(shape: S.Shape) -> Bool:
  match shape:
    case S.Many{of}:
      proper(of)
    case S.Dict{of}:
      proper(of)
    case S.Opt{of}:
      proper(of)
    case S.Named{_, of}:
      proper(of)
    case S.Strict{+of}:
      Bool.and(is_record(of), proper(of))
    case S.Row{+name, _, _, of, +rest}:
      Bool.and(Bool.and(is_record(rest), Bool.not(has(name, names(rest)))),
        Bool.and(proper(of), proper(rest)))
    case _:
      True{}
