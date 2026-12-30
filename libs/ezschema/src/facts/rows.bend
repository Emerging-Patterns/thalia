# What it takes for a record's rows to be declared right.
import Base
import ../shape.bend as S
import ../declared.bend as Declared
import ./bools.bend as Bools

# what `proper` asks of a row
def asked(+name: String, of: S.Shape, +rest: S.Shape) -> Bool:  # noqa: L001 only proofs read it
  Bool.and(Bool.and(Declared.is_record(rest),
    Bool.not(Declared.has(name, Declared.names(rest)))),
    Bool.and(Declared.proper(of), Declared.proper(rest)))

# the rest is a record
law record:
  for +name: String
  for +of: S.Shape
  for +rest: S.Shape
  for +hh: {asked(name, of, rest) == True{} : Bool}
  {Declared.is_record(rest) == True{} : Bool}

# from Bools.left
def record(name, of, rest, hh):
  Bools.left(Declared.is_record(rest),
    Bool.not(Declared.has(name, Declared.names(rest))),
    Bools.left(Bool.and(Declared.is_record(rest),
      Bool.not(Declared.has(name, Declared.names(rest)))),
      Bool.and(Declared.proper(of), Declared.proper(rest)), hh))

# with other names
law alone:
  for +name: String
  for +of: S.Shape
  for +rest: S.Shape
  for +hh: {asked(name, of, rest) == True{} : Bool}
  {Declared.has(name, Declared.names(rest)) == False{} : Bool}

# from Bools.not_true, Bools.right and Bools.left
def alone(name, of, rest, hh):
  Bools.not_true(Declared.has(name, Declared.names(rest)),
    Bools.right(Declared.is_record(rest),
      Bool.not(Declared.has(name, Declared.names(rest))),
      Bools.left(Bool.and(Declared.is_record(rest),
        Bool.not(Declared.has(name, Declared.names(rest)))),
        Bool.and(Declared.proper(of), Declared.proper(rest)), hh)))

# the field's own shape is declared right
law inside:
  for +name: String
  for +of: S.Shape
  for +rest: S.Shape
  for +hh: {asked(name, of, rest) == True{} : Bool}
  {Declared.proper(of) == True{} : Bool}

# from Bools.left and Bools.right
def inside(name, of, rest, hh):
  Bools.left(Declared.proper(of), Declared.proper(rest),
    Bools.right(Bool.and(Declared.is_record(rest),
      Bool.not(Declared.has(name, Declared.names(rest)))),
      Bool.and(Declared.proper(of), Declared.proper(rest)), hh))

# and the rest is
law proper:
  for +name: String
  for +of: S.Shape
  for +rest: S.Shape
  for +hh: {asked(name, of, rest) == True{} : Bool}
  {Declared.proper(rest) == True{} : Bool}

# from Bools.right
def proper(name, of, rest, hh):
  Bools.right(Declared.proper(of), Declared.proper(rest),
    Bools.right(Bool.and(Declared.is_record(rest),
      Bool.not(Declared.has(name, Declared.names(rest)))),
      Bool.and(Declared.proper(of), Declared.proper(rest)), hh))
