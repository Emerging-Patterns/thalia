# A record is filled by the names of its fields: `make` given each field's name
# and a value gives the record with exactly those values in those fields. After
# any other name there is nothing to go on with: what is left has the type
# TheNextFieldIs, which is no function, so that two texts that were swapped
# together with their names, a name typed wrong and a field left out are errors
# of the compiler.
#
# The inputs of a handler are not: they come in the order they are declared
# (laws/HandlersGetOnlyWhatFits.bend), and a function's names for them are its
# own.
import Base
import ./defs/Filled.bend as Defs
import ../src/shape.bend as S

# LAW: a record filled with the parts of a value, each after its field's name, is
# that value
law filled_by_name:
  for +shape: S.Shape
  for +value: S.Of(shape)
  Defs.Fills(shape, S.Of(shape), S.make(shape), value, value)

# LAW: a name that isn't the next field's takes no value
law other_name_stops:
  for +name: String
  for +given: String
  for A: Type
  for +other: {String.eq(given, name) == False{} : Bool}
  {S.Next(String.eq(given, name), name, given, A)
    == S.TheNextFieldIs<name, given> : Type}
