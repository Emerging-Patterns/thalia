# proofs of laws/StrictRecordsRefuseOthers.bend
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import ../laws/StrictRecordsRefuseOthers.bend as Laws
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../src/facts/strict.bend as Strict

def Laws.others_none(of, way, value, known):
  +at = {Check.At{way, value} : Check.At}
  +got = {Check.first(S.Of(of), Check.read(of, [at])) : Check.Read<S.Of(of)>}
  Equal.cong(Check.Read<S.Of(of)>, Check.Read<List<&2, S.Of(of)>>,
    one => Check.cons(S.Of(of), one, Check.Good{Nil{}}),
    Check.strict(S.Of(of), got, Declared.names(of), at), got,
    Strict.known_same(S.Of(of), got, Declared.names(of), at, known))

def Laws.stray_told(key, value, more, names, way, stray):
  %Equal.sym(Bool, Declared.has(key, names), False{}, stray) :
    {Check.stray.on(_, Value.JStr{key} <> way, value, Check.strays.in(more, names, way))
      == Check.wrong("extra_forbidden", Value.JStr{key} <> way, "Extra inputs are not permitted",
        value, Nil{}) <> Check.strays.in(more, names, way) : List<&2, Value.Json>}
  {==}

def Laws.field_passes(key, value, more, names, way, field):
  %Equal.sym(Bool, Declared.has(key, names), True{}, field) :
    {Check.stray.on(_, Value.JStr{key} <> way, value, Check.strays.in(more, names, way))
      == Check.strays.in(more, names, way) : List<&2, Value.Json>}
  {==}

def Laws.others_told(of, way, value, other):
  +names = {Declared.names(of) : List<&2, String>}
  %Equal.sym(Bool, Check.known(value, names), False{}, other) :
    {Check.cons(S.Of(of), Check.strict.on(S.Of(of), _,
        Check.first(S.Of(of), Check.read(of, [Check.At{way, value}])), value, names, way),
      Check.Good{Nil{}})
      == Check.cons(S.Of(of), Check.also(S.Of(of),
        Check.first(S.Of(of), Check.read(of, [Check.At{way, value}])),
        Check.strays(value, names, way)), Check.Good{Nil{}})
      : Check.Read<List<&2, S.Of(of)>>}
  {==}

# from strict_good's second part
def second(
  -one: Type,
  -two: Type,
  hold: one & two
) -> two:
  (_, got) = hold
  got

def Laws.read_had_none(of, way, value, got, read):
  +at = {Check.At{way, value} : Check.At}
  +one = {Check.first(S.Of(of), Check.read(of, [at])) : Check.Read<S.Of(of)>}
  second({one == Check.Good{got} : Check.Read<S.Of(of)>},
    {Check.known(value, Declared.names(of)) == True{} : Bool},
    Strict.strict_good(S.Of(of), one, Declared.names(of), at, got, read))

def Laws.schema_closed(_refs, _of):
  {==}
