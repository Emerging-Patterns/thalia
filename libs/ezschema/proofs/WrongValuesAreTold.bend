# proofs of laws/WrongValuesAreTold.bend
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../laws/WrongValuesAreTold.bend as Laws
import ../src/check.bend as Check
import ../src/facts.bend as Facts
import ../src/facts/defs/reads.bend as Defs
import ../src/shape.bend as S

def Laws.wrong_told(shape, ats, errors, proper, wrong):
  Facts.wrong_told(shape, ats, errors, proper, wrong)

def Laws.both_told(_A, _B, _one, _two):
  {==}

# with an error on the way to it, no list of values is read
law none_read:
  for -A: Data
  for +error: Value.Json
  for got: Check.Read<A>
  {Defs.sound(List<&2, A>, _values => False{},
    Check.cons(A, Check.after(A, [error], got), Check.Good{Nil{}})) == True{}
    : Bool}

def none_read(A, error, got):
  match got:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

def Laws.no_list_told(of, way, value, other):
  +at = {Check.At{way, value} : Check.At}
  %Equal.sym(Bool, Json.is_arr(value), False{}, other) :
    {Defs.sound(List<&2, List<&2, S.Of(of)>>, _values => False{},
      Check.cons(List<&2, S.Of(of)>, Check.after(List<&2, S.Of(of)>,
        Check.none.if(_, _u => Check.errors.of(Unit, Check.refuse(Unit,
          "list_type", "a valid list", at))), Check.read(of, Check.items(at))),
        Check.Good{Nil{}})) == True{} : Bool}
  none_read(List<&2, S.Of(of)>, Check.wrong("list_type", way,
    "Input should be a valid list", value, Nil{}),
    Check.read(of, Check.items(at)))
