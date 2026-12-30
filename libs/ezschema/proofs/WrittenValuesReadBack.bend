# proofs of laws/WrittenValuesReadBack.bend
import Base
import ezjson@1.13.0.0/src/value.bend as Value
import ../laws/WrittenValuesReadBack.bend as Laws
import ../main.bend as E
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/facts.bend as Facts
import ../src/quick.bend as Quick
import ../src/facts/digits.bend as Digits

def Laws.value_back(shape, value, way, proper, fit, plain):
  Facts.value_back(shape, value, way, proper, fit, plain)

def Laws.read_back(shape, value, proper, fit, plain):
  +json = {S.json(shape, value) : Value.Json}
  %Equal.sym(Check.Read<S.Of(shape)>, Quick.value(shape, Nil{}, json),
    Check.first(S.Of(shape), Check.read(shape, [Check.At{Nil{}, json}])),
    Facts.quick_value(shape, Nil{}, json)) :
    {E.read.done(S.Of(shape), _) == Done{value} : E.Read(S.Of(shape))}
  Equal.cong(Check.Read<List<&2, S.Of(shape)>>, E.Read(S.Of(shape)),
    xx => E.read.done(S.Of(shape), Check.first(S.Of(shape), xx)),
    Check.read(shape, [Check.At{Nil{}, S.json(shape, value)}]),
    Check.Good{[value]},
    Facts.value_back(shape, value, Nil{}, proper, fit, plain))

def Laws.digits_back(size):
  Digits.plus_back(size)

def Laws.minus_back(size):
  Digits.minus_back(size)
