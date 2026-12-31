# What is written of a value and read again is the same value: for every shape,
# however deep, and every value that fits it (src/facts/defs/values.bend, `fit`).
# What one side writes is what the other side reads, and a default that is
# declared as a value arrives as that value. The shape is declared right when
# no record in it has two fields of one name (src/declared.bend, `proper`).
#
# Two values have no JSON of their own (`plain`): a null inside a nullable, or
# inside an optional whose shape isn't nullable (an `any` that holds null),
# which reads as none, and `-0`, which `minus` never makes. An optional nullable
# keeps both of its nones apart: one is left out, the other written as null. A
# number by its digits keeps them all, `12.40` too.
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import ../src/facts/defs/values.bend as Values
import ../src/shape.bend as S
import ../src/number.bend as N
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../main.bend as E

# LAW: the JSON of a value is read as that value, wherever it is
law value_back:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +way: List<&2, Value.Json>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +fit: {Values.fit(shape, [value]) == True{} : Bool}
  for +plain: {Values.plain(shape, [value]) == True{} : Bool}
  {Check.read(shape, [Check.At{way, S.json(shape, value)}])
    == Check.Good{[value]} : Check.Read<List<&2, S.Of(shape)>>}

# LAW: so `read` gives back what was written
law read_back:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +fit: {Values.fit(shape, [value]) == True{} : Bool}
  for +plain: {Values.plain(shape, [value]) == True{} : Bool}
  {E.read(shape, S.json(shape, value)) == Done{value} : E.Read(S.Of(shape))}

# LAW: a whole number's text says that number, all 4294967296 of them
law digits_back:
  for +size: U32
  {N.count(N.digits(size)) == N.Is{N.Plus{size}} : N.Count}

# LAW: so does one below 0
law minus_back:
  for +size: U32
  {N.count(N.show(N.Minus{size})) == N.Is{N.minus(size)} : N.Count}
