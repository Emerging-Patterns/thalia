# Of some shapes every value there is reads back, so that nobody has to look
# at the value to know (src/sure.bend, `sure`): those declared right in which
# nothing is bounded, named by `one_of`, a number by its digits, a number below
# 0 or an `object()`, and in which nothing that may be missing or null holds an
# `any`, an `object()` or another that may be null. A server that answers with
# such a shape needn't hold its answer against it.
#
# Internal: which shapes these are may grow. That a shape is one says what is
# here; that one is not says nothing.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ../src/facts/defs/values.bend as Values
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../src/sure.bend as Sure

# LAW: the JSON of any value of such a shape is read as that value
law sure_back:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +way: List<&2, Value.Json>
  for +sure: {Sure.sure(shape) == True{} : Bool}
  {Check.read(shape, [Check.At{way, S.json(shape, value)}])
    == Check.Good{[value]} : Check.Read<List<&2, S.Of(shape)>>}

# LAW: any values of it fit
law free_fits:
  for +shape: S.Shape
  for +values: List<&2, S.Of(shape)>
  for +free: {Sure.free(shape) == True{} : Bool}
  {Values.fit(shape, values) == True{} : Bool}

# LAW: and it is declared right
law sure_proper:
  for +shape: S.Shape
  for +sure: {Sure.sure(shape) == True{} : Bool}
  {Declared.proper(shape) == True{} : Bool}
