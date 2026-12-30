# A value that was read fits its shape, whatever the JSON was: a text of names
# is one of them, a text of a form has it, a whole number is within its bounds and no other number
# became it by running over, a number's digits are a number, an object is one,
# and all that is in a list or a record fits too
# (src/facts/defs/values.bend, `fit`).
import Base
import ../src/facts/defs/reads.bend as Defs
import ../src/facts/defs/values.bend as Values
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../main.bend as E
import ./defs/Results.bend as Results
import ezjson@1.14.0.0/src/value.bend as Value

# LAW: what is read fits
law read_fits:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +values: List<&2, S.Of(shape)>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +good: {Check.read(shape, ats) == Check.Good{values}
    : Check.Read<List<&2, S.Of(shape)>>}
  {Values.fit(shape, values) == True{} : Bool}

# LAW: there are as many values as there was JSON for them
law read_all:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +values: List<&2, S.Of(shape)>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +good: {Check.read(shape, ats) == Check.Good{values}
    : Check.Read<List<&2, S.Of(shape)>>}
  {Defs.as_many(S.Of(shape), ats, values) == True{} : Bool}

# LAW: so what `read` gives fits, or it tells something
law read_sound:
  for +shape: S.Shape
  for +value: Value.Json
  for +proper: {Declared.proper(shape) == True{} : Bool}
  {Results.fits_or_told(shape, E.read(shape, value)) == True{} : Bool}
