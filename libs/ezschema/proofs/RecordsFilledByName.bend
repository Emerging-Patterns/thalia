# proofs of laws/RecordsFilledByName.bend
import Base
import ../laws/RecordsFilledByName.bend as Laws
import ../laws/defs/Filled.bend as Defs
import ../src/shape.bend as S
import ../src/facts/bools.bend as Bools
import ../src/facts/text.bend as Text

# a field's own name is taken
law name_taken:
  for same: Bool
  for -name: String
  for -given: String
  for -A: Type
  for -value: A
  for -go: A -> Type
  for ee: {same == True{} : Bool}
  for hh: go(value)
  Defs.Taken(same, name, given, A, S.next(same, name, given, A, value), go)

def name_taken(same, name, given, A, value, go, ee, hh):
  match same:
    case True{}:
      hh
    case False{}:
      Bools.impossible(ee)

# what is done with a value is done with the parts it was filled with
law filled_done:
  for +shape: S.Shape
  for -R: Type
  for -done: S.Of(shape) -> R
  for +value: S.Of(shape)
  Defs.Fills(shape, R, S.make.on(shape, R, done), value, done(value))

def filled_done(shape, R, done, value):
  match shape value:
    case S.Named{_, +of} value:
      filled_done(of, R, done, value)
    case S.Strict{+of} value:
      filled_done(of, R, done, value)
    case S.Dict{_} _:
      {==}
    case S.End{} Unit{}:
      {==}
    case S.Row{+name, _, +presence, +of, +rest} Tuple{+one, +others}:
      name_taken(String.eq(name, name), name, name,
        S.Held(presence, S.Of(of)) -> S.Makes(rest, R),
        first => S.make.on(rest, R, more => done((first, more))),
        next => Defs.Fills(rest, R, next(one), others, done((one, others))),
        Text.text_same(name),
        filled_done(rest, R, more => done((one, more)), others))
    case S.Str{} _:
      {==}
    case S.One{_} _:
      {==}
    case S.Formed{_} _:
      {==}
    case S.Whole{_, _} _:
      {==}
    case S.Signed{_, _} _:
      {==}
    case S.Dec{} _:
      {==}
    case S.Flag{} _:
      {==}
    case S.Many{_} _:
      {==}
    case S.Opt{_} _:
      {==}
    case S.Obj{} _:
      {==}
    case S.Any{} _:
      {==}

def Laws.filled_by_name(shape, value):
  filled_done(shape, S.Of(shape), xx => xx, value)

def Laws.other_name_stops(name, given, A, other):
  Equal.cong(Bool, Type, xx => S.Next(xx, name, given, A),
    String.eq(given, name), False{}, other)
