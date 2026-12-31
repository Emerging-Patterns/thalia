# Every value of a free shape fits it and has a JSON of its own.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ./defs/values.bend as Values
import ../number.bend as N
import ../shape.bend as S
import ../check.bend as Check
import ../sure.bend as Sure
import ./bools.bend as Bools
import ./json_numbers.bend as JsonNumbers
import ./text.bend as Text
import ./writes.bend as Writes

# --- numbers ---

# a bit more at the end leaves a word that is not below 0 so
law not_below.bit:
  for +bit: Bool
  for +rest: Cmp
  for +ih: {Cmp.is_lt(rest) == False{} : Bool}
  {Cmp.is_lt(Word.cmp.fin(bit, False{}, rest)) == False{} : Bool}

def not_below.bit(bit, rest, ih):
  match bit rest:
    case _ LT{}:
      ih
    case True{} EQ{}:
      {==}
    case False{} EQ{}:
      {==}
    case _ GT{}:
      {==}

# no word is below 0
law not_below:
  for +nn: Nat
  for +ww: Word(nn)
  {Cmp.is_lt(Word.cmp(nn, ww, Word.zero(nn))) == False{} : Bool}

# by induction on nn
def not_below(nn, ww):
  match nn ww:
    case 0n WNil{}:
      {==}
    case 1n+(+pp) WCon{+bit, +tail}:
      not_below.bit(bit, Word.cmp(pp, tail, Word.zero(pp)), not_below(pp, tail))

# no number is below 0
law none_below:
  for +value: U32
  {U32.is_lt(value, 0) == False{} : Bool}

# as its word isn't
def none_below(value):
  match value:
    case U32{+ww}:
      not_below(32n, ww)

# any number is within no bounds
law unbounded_fits:
  for +value: U32
  for +low: U32
  for +high: Maybe<&2, U32>
  for +hh: {Sure.unbounded(low, high) == True{} : Bool}
  {Bool.and(Bool.not(U32.is_lt(value, low)), Values.under(value, high))
    == True{} : Bool}

# by none_below, `low` being 0
def unbounded_fits(value, low, high, hh):
  match high:
    case Some{+most}:
      Empty.absurd({Bool.and(Bool.not(U32.is_lt(value, low)),
        Values.under(value, Some{most})) == True{} : Bool},
        Bools.impossible(hh))
    case None{}:
      %Equal.sym(U32, low, 0, Text.number_equal(low, 0, hh)) :
        {Bool.and(Bool.not(U32.is_lt(value, _)), True{}) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(value, 0), False{}, none_below(value)) :
        {Bool.and(Bool.not(_), True{}) == True{} : Bool}
      {==}

# --- what may be null ---

# an object with one more member is null when it was
law put_null:
  for +name: String
  for +values: List<&2, Value.Json>
  for +obj: Value.Json
  {Check.is_null(S.put(name, values, obj)) == Check.is_null(obj) : Bool}

# by the cases of values and obj
def put_null(name, values, obj):
  match values obj:
    case Nil{} _:
      {==}
    case Con{_, _} Value.JNull{}:
      {==}
    case Con{_, _} Value.JBool{_}:
      {==}
    case Con{_, _} Value.JNum{_}:
      {==}
    case Con{_, _} Value.JStr{_}:
      {==}
    case Con{_, _} Value.JArr{_}:
      {==}
    case Con{_, _} Value.JObj{_}:
      {==}
    case Con{_, _} Value.JNil{}:
      {==}
    case Con{_, _} Value.JCons{_, _}:
      {==}
    case Con{_, _} Value.JPair{_, _, _}:
      {==}
    case Con{_, _} Value.JSpan{_, _}:
      {==}
    case Con{_, _} Value.JBind{_, _, _, _}:
      {==}

# nor is a whole number
law number_told:
  for +value: N.Int
  {Bool.not(Check.is_null(Json.num(N.show(value)))) == True{} : Bool}

# as it is written by its digits
def number_told(value):
  %Equal.sym(Value.Json, Json.num(N.show(value)), Value.JNum{N.show(value)},
    JsonNumbers.as_written(N.show(value), JsonNumbers.int_ok(value))) :
    {Bool.not(Check.is_null(_)) == True{} : Bool}
  {==}

# what is written of a shape that is never null isn't
law never_told:
  for +shape: S.Shape
  for +values: List<&2, S.Of(shape)>
  for +never: {Sure.never_null(shape) == True{} : Bool}
  {Values.told(S.write(shape, values)) == True{} : Bool}

# by induction on shape
def never_told(shape, values, never):
  match shape values:
    case +shape Nil{}:
      %Equal.sym(List<&2, Value.Json>, S.write(shape, Nil{}), Nil{},
        Writes.write_none(shape)) : {Values.told(_) == True{} : Bool}
      {==}
    case S.Str{} Con{_, _}:
      {==}
    case S.One{_} Con{_, _}:
      {==}
    case S.Formed{_} Con{_, _}:
      {==}
    case S.Whole{_, _} Con{+value, _}:
      number_told(N.Plus{value})
    case S.Signed{_, _} Con{+value, _}:
      number_told(value)
    case S.Dec{} Con{+value, +more}:
      Empty.absurd({Values.told(S.write(S.Dec{}, value <> more)) == True{}
        : Bool}, Bools.impossible(never))
    case S.Flag{} Con{_, _}:
      {==}
    case S.Many{_} Con{_, _}:
      {==}
    case S.Opt{+of} Con{+value, +more}:
      Empty.absurd({Values.told(S.write(S.Opt{of}, value <> more)) == True{}
        : Bool}, Bools.impossible(never))
    case S.Obj{} Con{+value, _}:
      Empty.absurd({Bool.not(Check.is_null(value)) == True{} : Bool},
        Bools.impossible(never))
    case S.Any{} Con{+value, _}:
      Empty.absurd({Bool.not(Check.is_null(value)) == True{} : Bool},
        Bools.impossible(never))
    case S.End{} Con{_, _}:
      {==}
    case S.Named{_, +of} Con{+value, _}:
      %Writes.write_one(of, value) : {Values.told(_) == True{} : Bool}
      never_told(of, [value], never)
    case S.Strict{+of} Con{+value, _}:
      %Writes.write_one(of, value) : {Values.told(_) == True{} : Bool}
      never_told(of, [value], never)
    case S.Dict{+of} Con{+value, _}:
      %Writes.write_one(S.Dict{of}, value) : {Values.told(_) == True{} : Bool}
      {==}
    case S.Row{+name, _, +presence, +of, +rest} Con{(+value, +others), _}:
      %Equal.sym(Bool, Check.is_null(S.put(name,
        S.write(of, S.held(presence, S.Of(of), value)), S.json(rest, others))),
        Check.is_null(S.json(rest, others)), put_null(name,
          S.write(of, S.held(presence, S.Of(of), value)),
          S.json(rest, others))) : {Bool.not(_) == True{} : Bool}
      %Writes.write_one(rest, others) : {Values.told(_) == True{} : Bool}
      never_told(rest, [others], never)

# nor what is written of a field that may be missing
law tells_told:
  for +presence: S.Presence
  for +shape: S.Shape
  for +values: List<&2, S.Of(shape)>
  for +tells: {Sure.tells(presence, shape) == True{} : Bool}
  {Values.told.in(presence, shape, S.write(shape, values)) == True{} : Bool}

# by the cases of presence, with never_told
def tells_told(presence, shape, values, tells):
  match presence:
    case S.Optional{}:
      Bools.or_right(S.nullable(shape), Values.told(S.write(shape, values)),
        never_told(shape, values, tells))
    case S.Needed{}:
      {==}
    case S.Or{_}:
      {==}
    case S.Omittable{}:
      {==}

# --- values ---

# every value of a free shape fits it
law free_fits:
  for +shape: S.Shape
  for +values: List<&2, S.Of(shape)>
  for +free: {Sure.free(shape) == True{} : Bool}
  {Values.fit(shape, values) == True{} : Bool}

# by induction on shape and values
def free_fits(shape, values, free):
  match shape values:
    case _ Nil{}:
      {==}
    case S.Str{} Con{_, more}:
      free_fits(S.Str{}, more, free)
    case S.Flag{} Con{_, more}:
      free_fits(S.Flag{}, more, free)
    case S.Any{} Con{_, more}:
      free_fits(S.Any{}, more, free)
    case S.End{} Con{_, more}:
      free_fits(S.End{}, more, free)
    case S.One{+names} Con{+value, +more}:
      Empty.absurd({Values.fit(S.One{names}, value <> more) == True{} : Bool},
        Bools.impossible(free))
    case S.Formed{+form} Con{+value, +more}:
      Empty.absurd({Values.fit(S.Formed{form}, value <> more) == True{} : Bool},
        Bools.impossible(free))
    case S.Signed{+low, +high} Con{+value, +more}:
      Empty.absurd({Values.fit(S.Signed{low, high}, value <> more) == True{}
        : Bool}, Bools.impossible(free))
    case S.Dec{} Con{+value, +more}:
      Empty.absurd({Values.fit(S.Dec{}, value <> more) == True{} : Bool},
        Bools.impossible(free))
    case S.Obj{} Con{+value, +more}:
      Empty.absurd({Values.fit(S.Obj{}, value <> more) == True{} : Bool},
        Bools.impossible(free))
    case S.Whole{+low, +high} Con{+value, +more}:
      Bools.both(Bool.and(Bool.not(U32.is_lt(value, low)),
        Values.under(value, high)), Values.fit(S.Whole{low, high}, more),
        unbounded_fits(value, low, high, free),
        free_fits(S.Whole{low, high}, more, free))
    case S.Many{+of} Con{+value, +more}:
      Bools.both(Values.fit(of, value), Values.fit(S.Many{of}, more),
        free_fits(of, value, free), free_fits(S.Many{of}, more, free))
    case S.Opt{+of} Con{+value, +more}:
      Bools.both(Values.fit(of, S.some(S.Of(of), value)),
        Values.fit(S.Opt{of}, more), free_fits(of, S.some(S.Of(of), value),
          Bools.right(Sure.never_null(of), Sure.free(of), free)),
        free_fits(S.Opt{of}, more, free))
    case S.Named{+name, +of} Con{+value, +more}:
      Bools.both(Values.fit(of, [value]), Values.fit(S.Named{name, of}, more),
        free_fits(of, [value], free), free_fits(S.Named{name, of}, more, free))
    case S.Strict{+of} Con{+value, +more}:
      Bools.both(Values.fit(of, [value]), Values.fit(S.Strict{of}, more),
        free_fits(of, [value], free), free_fits(S.Strict{of}, more, free))
    case S.Dict{+of} Con{+value, +more}:
      Empty.absurd({Values.fit(S.Dict{of}, value <> more) == True{} : Bool}, Bools.impossible(free))
    case S.Row{+name, +says, +presence, +of, +rest} Con{(+value, +others), +more}:
      +held = {S.held(presence, S.Of(of), value) : List<&2, S.Of(of)>}
      +row = {S.Row{name, says, presence, of, rest} : S.Shape}
      +this = {Bool.and(Sure.tells(presence, of), Sure.free(of)) : Bool}
      Bools.both(Bool.and(Values.fit(of, held), Values.fit(rest, [others])),
        Values.fit(row, more),
        Bools.both(Values.fit(of, held), Values.fit(rest, [others]),
          free_fits(of, held, Bools.right(Sure.tells(presence, of),
            Sure.free(of), Bools.left(this, Sure.free(rest), free))),
          free_fits(rest, [others], Bools.right(this, Sure.free(rest), free))),
        free_fits(row, more, free))

# and has a JSON of its own
law free_plain:
  for +shape: S.Shape
  for +values: List<&2, S.Of(shape)>
  for +free: {Sure.free(shape) == True{} : Bool}
  {Values.plain(shape, values) == True{} : Bool}

# by induction on shape and values, with never_told and tells_told
def free_plain(shape, values, free):
  match shape values:
    case _ Nil{}:
      {==}
    case S.Str{} Con{_, more}:
      free_plain(S.Str{}, more, free)
    case S.Flag{} Con{_, more}:
      free_plain(S.Flag{}, more, free)
    case S.Any{} Con{_, more}:
      free_plain(S.Any{}, more, free)
    case S.End{} Con{_, more}:
      free_plain(S.End{}, more, free)
    case S.One{+names} Con{_, more}:
      free_plain(S.One{names}, more, free)
    case S.Formed{+form} Con{_, more}:
      free_plain(S.Formed{form}, more, free)
    case S.Dec{} Con{_, more}:
      free_plain(S.Dec{}, more, free)
    case S.Obj{} Con{_, more}:
      free_plain(S.Obj{}, more, free)
    case S.Whole{+low, +high} Con{_, more}:
      free_plain(S.Whole{low, high}, more, free)
    case S.Signed{+low, +high} Con{+value, +more}:
      Empty.absurd({Values.plain(S.Signed{low, high}, value <> more) == True{}
        : Bool}, Bools.impossible(free))
    case S.Many{+of} Con{+value, +more}:
      Bools.both(Values.plain(of, value), Values.plain(S.Many{of}, more),
        free_plain(of, value, free), free_plain(S.Many{of}, more, free))
    case S.Opt{+of} Con{+value, +more}:
      +some = {S.some(S.Of(of), value) : List<&2, S.Of(of)>}
      Bools.both(Bool.and(Values.told(S.write(of, some)),
        Values.plain(of, some)), Values.plain(S.Opt{of}, more),
        Bools.both(Values.told(S.write(of, some)), Values.plain(of, some),
          never_told(of, some,
            Bools.left(Sure.never_null(of), Sure.free(of), free)),
          free_plain(of, some,
            Bools.right(Sure.never_null(of), Sure.free(of), free))),
        free_plain(S.Opt{of}, more, free))
    case S.Named{+name, +of} Con{+value, +more}:
      Bools.both(Values.plain(of, [value]),
        Values.plain(S.Named{name, of}, more), free_plain(of, [value], free),
        free_plain(S.Named{name, of}, more, free))
    case S.Strict{+of} Con{+value, +more}:
      Bools.both(Values.plain(of, [value]),
        Values.plain(S.Strict{of}, more), free_plain(of, [value], free),
        free_plain(S.Strict{of}, more, free))
    case S.Dict{+of} Con{+value, +more}:
      Empty.absurd({Values.plain(S.Dict{of}, value <> more) == True{} : Bool}, Bools.impossible(free))
    case S.Row{+name, +says, +presence, +of, +rest} Con{(+value, +others), +more}:
      +held = {S.held(presence, S.Of(of), value) : List<&2, S.Of(of)>}
      +row = {S.Row{name, says, presence, of, rest} : S.Shape}
      +this = {Bool.and(Sure.tells(presence, of), Sure.free(of)) : Bool}
      +told = {Values.told.in(presence, of, S.write(of, held)) : Bool}
      +first = Bools.left(this, Sure.free(rest), free)
      Bools.both(Bool.and(Bool.and(told, Values.plain(of, held)),
        Values.plain(rest, [others])), Values.plain(row, more),
        Bools.both(Bool.and(told, Values.plain(of, held)),
          Values.plain(rest, [others]),
          Bools.both(told, Values.plain(of, held),
            tells_told(presence, of, held,
              Bools.left(Sure.tells(presence, of), Sure.free(of), first)),
            free_plain(of, held,
              Bools.right(Sure.tells(presence, of), Sure.free(of), first))),
          free_plain(rest, [others], Bools.right(this, Sure.free(rest), free))),
        free_plain(row, more, free))
