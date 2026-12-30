# proofs of laws/PathsMatchPartByPart.bend
import Base
import ezhttp@0.48.0.0/src/qs.bend as Qs
import 0x276b74d347d4e60f7ff43bd063cd8cf0/src/facts/text.bend as Text
import ../laws/PathsMatchPartByPart.bend as Laws
import ../src/declared.bend as Declared
import ../src/route.bend as R

# nothing before some pairs is those
law none_before:
  for +rest: Maybe<&2, List<&2, Qs.Kv()>>
  {R.both(Some{Nil{}}, rest) == rest : Maybe<&2, List<&2, Qs.Kv()>>}

def none_before(rest):
  match rest:
    case None{}:
      {==}
    case Some{_}:
      {==}

def Laws.input_part(want, got, route, parts, pairs, slot, full, rest):
  %Equal.sym(Bool, Declared.is_slot(want), True{}, slot) :
    {R.both(R.part(_, want, got), R.slots(route, parts))
      == Some{(Declared.slot(want), got) <> pairs}
      : Maybe<&2, List<&2, Qs.Kv()>>}
  %Equal.sym(Bool, String.is_empty(got), False{}, full) :
    {R.both(R.given(Bool.not(_), [(Declared.slot(want), got)]),
      R.slots(route, parts)) == Some{(Declared.slot(want), got) <> pairs}
      : Maybe<&2, List<&2, Qs.Kv()>>}
  %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>, R.slots(route, parts), Some{pairs},
    rest) :
    {R.both(Some{[(Declared.slot(want), got)]}, _)
      == Some{(Declared.slot(want), got) <> pairs}
      : Maybe<&2, List<&2, Qs.Kv()>>}
  {==}

def Laws.empty_part(want, route, parts, slot):
  %Equal.sym(Bool, Declared.is_slot(want), True{}, slot) :
    {R.both(R.part(_, want, ""), R.slots(route, parts)) == None{}
      : Maybe<&2, List<&2, Qs.Kv()>>}
  {==}

def Laws.same_part(want, route, parts, slot):
  %Equal.sym(Bool, Declared.is_slot(want), False{}, slot) :
    {R.both(R.part(_, want, want), R.slots(route, parts))
      == R.slots(route, parts) : Maybe<&2, List<&2, Qs.Kv()>>}
  %Equal.sym(Bool, String.eq(want, want), True{}, Text.text_same(want)) :
    {R.both(R.given(_, Nil{}), R.slots(route, parts))
      == R.slots(route, parts) : Maybe<&2, List<&2, Qs.Kv()>>}
  none_before(R.slots(route, parts))

def Laws.other_part(want, got, route, parts, slot, other):
  %Equal.sym(Bool, Declared.is_slot(want), False{}, slot) :
    {R.both(R.part(_, want, got), R.slots(route, parts)) == None{}
      : Maybe<&2, List<&2, Qs.Kv()>>}
  %Equal.sym(Bool, String.eq(want, got), False{}, other) :
    {R.both(R.given(_, Nil{}), R.slots(route, parts)) == None{}
      : Maybe<&2, List<&2, Qs.Kv()>>}
  {==}

def Laws.as_many_parts(_part, _more):
  ({==}, {==})

def Laws.part_decoded(_part, _more):
  {==}
