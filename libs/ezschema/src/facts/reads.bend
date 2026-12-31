# JSON that says these values, step by step as it is read.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ../number.bend as N
import ../shape.bend as S
import ../check.bend as Check
import ../declared.bend as Declared
import ./defs/reads.bend as Defs
import ./strict.bend as Strict
import ./map.bend as Map
import ../dict.bend as Dict
import ezjson@1.14.0.0/main.bend as Json

# what has to be read of the values of a list, for these to be the ones read
def Reads(  # noqa: L001,S010 only proofs read it; a case for each shape
  shape: S.Shape,
  values: List<&2, S.Of(shape)>,
  ats: List<&2, Check.At>
) -> Type:
  match shape values ats:
    case _ Nil{} Nil{}:
      Unit
    case _ Nil{} Con{_, _}:
      Empty
    case _ Con{_, _} Nil{}:
      Empty
    case S.Str{} Con{value, more} Con{at, ats}:
      {Check.text(at) == Check.Good{value} : Check.Read<String>}
        & Reads(S.Str{}, more, ats)
    case S.One{+names} Con{value, more} Con{at, ats}:
      {Check.one(names, at) == Check.Good{value} : Check.Read<String>}
        & Reads(S.One{names}, more, ats)
    case S.Formed{+form} Con{value, more} Con{at, ats}:
      {Check.formed(form, at) == Check.Good{value} : Check.Read<String>}
        & Reads(S.Formed{form}, more, ats)
    case S.Whole{+low, +high} Con{value, more} Con{at, ats}:
      {Check.whole(low, high, at) == Check.Good{value} : Check.Read<U32>}
        & Reads(S.Whole{low, high}, more, ats)
    case S.Signed{+low, +high} Con{value, more} Con{at, ats}:
      {Check.signed(low, high, at) == Check.Good{value} : Check.Read<N.Int>}
        & Reads(S.Signed{low, high}, more, ats)
    case S.Dec{} Con{value, more} Con{at, ats}:
      {Check.decimal(at) == Check.Good{value} : Check.Read<S.Decimal>}
        & Reads(S.Dec{}, more, ats)
    case S.Flag{} Con{value, more} Con{at, ats}:
      {Check.flag(at) == Check.Good{value} : Check.Read<Bool>}
        & Reads(S.Flag{}, more, ats)
    case S.Obj{} Con{value, more} Con{at, ats}:
      {Check.object(at) == Check.Good{value} : Check.Read<Value.Json>}
        & Reads(S.Obj{}, more, ats)
    case S.Any{} Con{value, more} Con{at, ats}:
      {Check.value.of(at) == value : Value.Json}
        & Reads(S.Any{}, more, ats)
    case S.Many{+of} Con{value, more} Con{+at, ats}:
      {Check.not.list(at) == Nil{} : List<&2, Value.Json>}
        & Reads(of, value, Check.items(at)) & Reads(S.Many{of}, more, ats)
    case S.Opt{+of} Con{value, more} Con{at, ats}:
      Reads(of, S.some(S.Of(of), value), Check.unless.null(at))
        & Reads(S.Opt{of}, more, ats)
    case S.Named{+name, +of} Con{value, more} Con{at, ats}:
      Reads(of, [value], [at]) & Reads(S.Named{name, of}, more, ats)
    case S.Strict{+of} Con{value, more} Con{at, ats}:
      {Check.known(Check.value.of(at), Declared.names(of)) == True{} : Bool}
        & Reads(of, [value], [at]) & Reads(S.Strict{of}, more, ats)
    case S.Dict{+of} Con{+value, more} Con{+at, ats}:
      (({Check.not.map(at) == Nil{} : List<&2, Value.Json>}
        & {S.keys(Value.Json, Json.members(Check.value.of(at))) == S.keys(S.Of(of), value) : List<&2, String>})
        & {Check.doubled(Dict.twice(Json.members(Check.value.of(at))), Check.way.of(at)) == Nil{}
          : List<&2, Value.Json>})
        & Reads(of, S.items(S.Of(of), value), Check.entries(Json.members(Check.value.of(at)), Check.way.of(at)))
        & Reads(S.Dict{of}, more, ats)
    case S.End{} Con{_, more} Con{at, ats}:
      {Check.not.record(at) == Nil{} : List<&2, Value.Json>}
        & Reads(S.End{}, more, ats)
    case S.Row{+name, +says, +presence, +of, +rest} Con{(value, others), more}
      Con{+at, ats}:
      ({Defs.repeated.in(name, at) == Nil{} : List<&2, Value.Json>}
        & {Defs.lacking.in(presence, name, at) == Nil{}
          : List<&2, Value.Json>})
        & Reads(of, S.held(presence, S.Of(of), value),
          Defs.given.in(S.sent(presence, of), name, at))
        & Reads(rest, [others], [at])
        & Reads(S.Row{name, says, presence, of, rest}, more, ats)

# one value read and the rest are all of them
law cons_good:
  for -A: Data
  for +one: Check.Read<A>
  for +more: Check.Read<List<&2, A>>
  for +value: A
  for +values: List<&2, A>
  for +e1: {one == Check.Good{value} : Check.Read<A>}
  for +e2: {more == Check.Good{values} : Check.Read<List<&2, A>>}
  {Check.cons(A, one, more) == Check.Good{value <> values}
    : Check.Read<List<&2, A>>}

# by rewriting one side into the other
def cons_good(A, one, more, value, values, e1, e2):
  %Equal.sym(Check.Read<A>, one, Check.Good{value}, e1) :
    {Check.cons(A, _, more) == Check.Good{value <> values}
      : Check.Read<List<&2, A>>}
  %Equal.sym(Check.Read<List<&2, A>>, more, Check.Good{values}, e2) :
    {Check.cons(A, Check.Good{value}, _) == Check.Good{value <> values}
      : Check.Read<List<&2, A>>}
  {==}

# with nothing wrong on the way, what was read stays
law after_good:
  for -A: Data
  for +errors: List<&2, Value.Json>
  for +got: Check.Read<A>
  for +value: A
  for +e1: {errors == Nil{} : List<&2, Value.Json>}
  for +e2: {got == Check.Good{value} : Check.Read<A>}
  {Check.after(A, errors, got) == Check.Good{value} : Check.Read<A>}

# by rewriting one side into the other
def after_good(A, errors, got, value, e1, e2):
  %Equal.sym(List<&2, Value.Json>, errors, Nil{}, e1) :
    {Check.after(A, _, got) == Check.Good{value} : Check.Read<A>}
  Equal.cong(Check.Read<A>, Check.Read<A>, xx => Check.after(A, Nil{}, xx), got,
    Check.Good{value}, e2)

# two values read
law both_good:
  for -A: Data
  for -B: Data
  for +one: Check.Read<A>
  for +two: Check.Read<B>
  for +xx: A
  for +yy: B
  for +e1: {one == Check.Good{xx} : Check.Read<A>}
  for +e2: {two == Check.Good{yy} : Check.Read<B>}
  {Check.both(A, B, one, two) == Check.Good{(xx, yy)}
    : Check.Read<Sigma<&2, &2, A, _ => B>>}

# by rewriting one side into the other
def both_good(A, B, one, two, xx, yy, e1, e2):
  %Equal.sym(Check.Read<A>, one, Check.Good{xx}, e1) :
    {Check.both(A, B, _, two) == Check.Good{(xx, yy)}
      : Check.Read<Sigma<&2, &2, A, _ => B>>}
  %Equal.sym(Check.Read<B>, two, Check.Good{yy}, e2) :
    {Check.both(A, B, Check.Good{xx}, _) == Check.Good{(xx, yy)}
      : Check.Read<Sigma<&2, &2, A, _ => B>>}
  {==}

# a field's value is held as it was
law held_good:
  for +presence: S.Presence
  for -A: Data
  for +value: S.Held(presence, A)
  for +got: Check.Read<List<&2, A>>
  for +ee: {got == Check.Good{S.held(presence, A, value)}
    : Check.Read<List<&2, A>>}
  {Check.held(presence, A, got) == Check.Good{value}
    : Check.Read<S.Held(presence, A)>}

# by the cases of presence and value
def held_good(presence, A, value, got, ee):
  match presence value:
    case S.Optional{} None{}:
      Equal.cong(Check.Read<List<&2, A>>, Check.Read<Maybe<&2, A>>,
        xx => Check.perhaps(A, xx), got, Check.Good{Nil{}}, ee)
    case S.Optional{} Some{+value}:
      Equal.cong(Check.Read<List<&2, A>>, Check.Read<Maybe<&2, A>>,
        xx => Check.perhaps(A, xx), got, Check.Good{[value]}, ee)
    case S.Omittable{} None{}:
      Equal.cong(Check.Read<List<&2, A>>, Check.Read<Maybe<&2, A>>,
        xx => Check.perhaps(A, xx), got, Check.Good{Nil{}}, ee)
    case S.Omittable{} Some{+value}:
      Equal.cong(Check.Read<List<&2, A>>, Check.Read<Maybe<&2, A>>,
        xx => Check.perhaps(A, xx), got, Check.Good{[value]}, ee)
    case S.Needed{} value:
      Equal.cong(Check.Read<List<&2, A>>, Check.Read<A>,
        xx => Check.first(A, xx), got, Check.Good{[value]}, ee)
    case S.Or{_} value:
      Equal.cong(Check.Read<List<&2, A>>, Check.Read<A>,
        xx => Check.first(A, xx), got, Check.Good{[value]}, ee)

# a value there may be is read as it was
law perhaps_good:
  for -A: Data
  for +value: Maybe<&2, A>
  for +got: Check.Read<List<&2, A>>
  for +ee: {got == Check.Good{S.some(A, value)} : Check.Read<List<&2, A>>}
  {Check.perhaps(A, got) == Check.Good{value} : Check.Read<Maybe<&2, A>>}

# by the cases of value
def perhaps_good(A, value, got, ee):
  match value:
    case None{}:
      Equal.cong(Check.Read<List<&2, A>>, Check.Read<Maybe<&2, A>>,
        xx => Check.perhaps(A, xx), got, Check.Good{Nil{}}, ee)
    case Some{+value}:
      Equal.cong(Check.Read<List<&2, A>>, Check.Read<Maybe<&2, A>>,
        xx => Check.perhaps(A, xx), got, Check.Good{[value]}, ee)

# of no values, none are read
law read_none:
  for +shape: S.Shape
  {Check.read(shape, Nil{}) == Check.Good{Nil{}}
    : Check.Read<List<&2, S.Of(shape)>>}

# by the cases of shape
def read_none(shape):
  match shape:
    case S.Str{}:
      {==}
    case S.One{_}:
      {==}
    case S.Formed{_}:
      {==}
    case S.Whole{_, _}:
      {==}
    case S.Signed{_, _}:
      {==}
    case S.Dec{}:
      {==}
    case S.Flag{}:
      {==}
    case S.Many{_}:
      {==}
    case S.Opt{_}:
      {==}
    case S.Named{_, _}:
      {==}
    case S.Strict{_}:
      {==}
    case S.Dict{_}:
      {==}
    case S.Obj{}:
      {==}
    case S.Any{}:
      {==}
    case S.End{}:
      {==}
    case S.Row{_, _, _, _, _}:
      {==}

# nothing says a value, and a value that is said is one
law none_reads:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +more: List<&2, S.Of(shape)>
  for hold: Reads(shape, value <> more, Nil{})
  Empty

# by the cases of shape and value
def none_reads(shape, value, _more, hold):
  match shape value:
    case S.Str{} _:
      hold
    case S.One{_} _:
      hold
    case S.Formed{_} _:
      hold
    case S.Whole{_, _} _:
      hold
    case S.Signed{_, _} _:
      hold
    case S.Dec{} _:
      hold
    case S.Flag{} _:
      hold
    case S.Many{_} _:
      hold
    case S.Opt{_} _:
      hold
    case S.Named{_, _} _:
      hold
    case S.Strict{_} _:
      hold
    case S.Dict{_} _:
      hold
    case S.Obj{} _:
      hold
    case S.Any{} _:
      hold
    case S.End{} _:
      hold
    case S.Row{_, _, _, _, _} Tuple{_, _}:
      hold

# nor is there one of nothing
law reads_none:
  for +shape: S.Shape
  for +at: Check.At
  for +ats: List<&2, Check.At>
  for hold: Reads(shape, Nil{}, at <> ats)
  Empty

# by the cases of shape
def reads_none(shape, _at, _ats, hold):
  match shape:
    case S.Str{}:
      hold
    case S.One{_}:
      hold
    case S.Formed{_}:
      hold
    case S.Whole{_, _}:
      hold
    case S.Signed{_, _}:
      hold
    case S.Dec{}:
      hold
    case S.Flag{}:
      hold
    case S.Many{_}:
      hold
    case S.Opt{_}:
      hold
    case S.Named{_, _}:
      hold
    case S.Strict{_}:
      hold
    case S.Dict{_}:
      hold
    case S.Obj{}:
      hold
    case S.Any{}:
      hold
    case S.End{}:
      hold
    case S.Row{_, _, _, _, _}:
      hold

# JSON that says these values is read as them
law reads_good:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +values: List<&2, S.Of(shape)>
  for hold: Reads(shape, values, ats)
  {Check.read(shape, ats) == Check.Good{values}
    : Check.Read<List<&2, S.Of(shape)>>}

# by induction on shape, ats and values
def reads_good(shape, ats, values, hold):
  match shape ats values:
    case shape Nil{} Nil{}:
      read_none(shape)
    case shape Nil{} Con{+value, +more}:
      Empty.absurd({Check.read(shape, Nil{}) == Check.Good{value <> more}
        : Check.Read<List<&2, S.Of(shape)>>}, none_reads(shape, value, more,
          hold))
    case shape Con{+at, +ats} Nil{}:
      Empty.absurd({Check.read(shape, at <> ats) == Check.Good{Nil{}}
        : Check.Read<List<&2, S.Of(shape)>>}, reads_none(shape, at, ats, hold))
    case S.Str{} Con{+at, +ats} Con{+value, +more}:
      (one, rest) = hold
      cons_good(String, Check.text(at), Check.read(S.Str{}, ats), value, more,
        one, reads_good(S.Str{}, ats, more, rest))
    case S.One{+names} Con{+at, +ats} Con{+value, +more}:
      (one, rest) = hold
      cons_good(String, Check.one(names, at), Check.read(S.One{names}, ats),
        value, more, one, reads_good(S.One{names}, ats, more, rest))
    case S.Formed{+form} Con{+at, +ats} Con{+value, +more}:
      (one, rest) = hold
      cons_good(String, Check.formed(form, at), Check.read(S.Formed{form}, ats),
        value, more, one, reads_good(S.Formed{form}, ats, more, rest))
    case S.Whole{+low, +high} Con{+at, +ats} Con{+value, +more}:
      (one, rest) = hold
      cons_good(U32, Check.whole(low, high, at),
        Check.read(S.Whole{low, high}, ats), value, more, one,
        reads_good(S.Whole{low, high}, ats, more, rest))
    case S.Signed{+low, +high} Con{+at, +ats} Con{+value, +more}:
      (one, rest) = hold
      cons_good(N.Int, Check.signed(low, high, at),
        Check.read(S.Signed{low, high}, ats), value, more, one,
        reads_good(S.Signed{low, high}, ats, more, rest))
    case S.Dec{} Con{+at, +ats} Con{+value, +more}:
      (one, rest) = hold
      cons_good(S.Decimal, Check.decimal(at), Check.read(S.Dec{}, ats), value,
        more, one, reads_good(S.Dec{}, ats, more, rest))
    case S.Flag{} Con{+at, +ats} Con{+value, +more}:
      (one, rest) = hold
      cons_good(Bool, Check.flag(at), Check.read(S.Flag{}, ats), value, more,
        one, reads_good(S.Flag{}, ats, more, rest))
    case S.Obj{} Con{+at, +ats} Con{+value, +more}:
      (one, rest) = hold
      cons_good(Value.Json, Check.object(at), Check.read(S.Obj{}, ats), value,
        more, one, reads_good(S.Obj{}, ats, more, rest))
    case S.Any{} Con{+at, +ats} Con{+value, +more}:
      (one, rest) = hold
      cons_good(Value.Json, Check.Good{Check.value.of(at)},
        Check.read(S.Any{}, ats), value, more,
        Equal.cong(Value.Json, Check.Read<Value.Json>, xx => Check.Good{xx},
          Check.value.of(at), value, one),
        reads_good(S.Any{}, ats, more, rest))
    case S.Many{+of} Con{+at, +ats} Con{+value, +more}:
      (list, others) = hold
      (one, rest) = others
      cons_good(List<&2, S.Of(of)>,
        Check.after(List<&2, S.Of(of)>, Check.not.list(at),
          Check.read(of, Check.items(at))), Check.read(S.Many{of}, ats), value,
        more,
        after_good(List<&2, S.Of(of)>, Check.not.list(at),
          Check.read(of, Check.items(at)), value, list,
          reads_good(of, Check.items(at), value, one)),
        reads_good(S.Many{of}, ats, more, rest))
    case S.Opt{+of} Con{+at, +ats} Con{+value, +more}:
      (one, rest) = hold
      cons_good(Maybe<&2, S.Of(of)>,
        Check.perhaps(S.Of(of), Check.read(of, Check.unless.null(at))),
        Check.read(S.Opt{of}, ats), value, more,
        perhaps_good(S.Of(of), value, Check.read(of, Check.unless.null(at)),
          reads_good(of, Check.unless.null(at), S.some(S.Of(of), value), one)),
        reads_good(S.Opt{of}, ats, more, rest))
    case S.Named{+name, +of} Con{+at, +ats} Con{+value, +more}:
      (one, rest) = hold
      cons_good(S.Of(of), Check.first(S.Of(of), Check.read(of, [at])),
        Check.read(S.Named{name, of}, ats), value, more,
        Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<S.Of(of)>,
          xx => Check.first(S.Of(of), xx), Check.read(of, [at]),
          Check.Good{[value]}, reads_good(of, [at], [value], one)),
        reads_good(S.Named{name, of}, ats, more, rest))
    case S.Strict{+of} Con{+at, +ats} Con{+value, +more}:
      (clean, two) = hold
      (one, rest) = two
      +names = {Declared.names(of) : List<&2, String>}
      cons_good(S.Of(of),
        Check.strict(S.Of(of), Check.first(S.Of(of), Check.read(of, [at])), names, at),
        Check.read(S.Strict{of}, ats), value, more,
        Equal.trans(Check.Read<S.Of(of)>,
          Check.strict(S.Of(of), Check.first(S.Of(of), Check.read(of, [at])), names, at),
          Check.first(S.Of(of), Check.read(of, [at])), Check.Good{value},
          Strict.known_same(S.Of(of), Check.first(S.Of(of), Check.read(of, [at])), names, at, clean),
          Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<S.Of(of)>,
            xx => Check.first(S.Of(of), xx), Check.read(of, [at]),
            Check.Good{[value]}, reads_good(of, [at], [value], one))),
        reads_good(S.Strict{of}, ats, more, rest))
    case S.Dict{+of} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
      (head, two) = hold
      (shaped, quiet) = head
      (object, keys) = shaped
      (one, rest) = two
      +members = {Json.members(json) : List<&2, Value.Member()>}
      +items = {S.items(S.Of(of), value) : List<&2, S.Of(of)>}
      +got = {Check.read(of, Check.entries(members, way)) : Check.Read<List<&2, S.Of(of)>>}
      cons_good(S.Of(S.Dict{of}), Check.map(S.Of(of), Check.At{way, json}, members, got),
        Check.read(S.Dict{of}, ats), value, more,
        Equal.trans(Check.Read<S.Of(S.Dict{of})>, Check.map(S.Of(of), Check.At{way, json}, members, got),
          Check.Good{S.zip(S.Of(of), S.keys(Value.Json, members), items)}, Check.Good{value},
          Map.map_good(S.Of(of), way, json, members, got, items, object, quiet,
            reads_good(of, Check.entries(members, way), items, one)),
          Equal.trans(Check.Read<S.Of(S.Dict{of})>,
            Check.Good{S.zip(S.Of(of), S.keys(Value.Json, members), items)},
            Check.Good{S.zip(S.Of(of), S.keys(S.Of(of), value), items)}, Check.Good{value},
            Equal.cong(List<&2, String>, Check.Read<S.Of(S.Dict{of})>,
              names => Check.Good{S.zip(S.Of(of), names, items)}, S.keys(Value.Json, members),
              S.keys(S.Of(of), value), keys),
            Equal.cong(S.Of(S.Dict{of}), Check.Read<S.Of(S.Dict{of})>, all => Check.Good{all},
              S.zip(S.Of(of), S.keys(S.Of(of), value), items), value, Map.zip_back(S.Of(of), value)))),
        reads_good(S.Dict{of}, ats, more, rest))
    case S.End{} Con{+at, +ats} Con{Unit{}, +more}:
      (one, rest) = hold
      cons_good(Unit, Check.after(Unit, Check.not.record(at),
          Check.Good{Unit{}}), Check.read(S.End{}, ats), Unit{}, more,
        after_good(Unit, Check.not.record(at), Check.Good{Unit{}}, Unit{}, one,
          {==}), reads_good(S.End{}, ats, more, rest))
    case S.Row{+name, +says, +presence, +of, +rest} Con{+at, +ats}
      Con{Tuple{+value, +others}, +more}:
      (none, two) = hold
      (clean, bare) = none
      (one, three) = two
      (left, four) = three
      cons_good(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Check.both(S.Held(presence, S.Of(of)), S.Of(rest),
          Check.after(S.Held(presence, S.Of(of)), Defs.repeated.in(name, at),
            Check.after(S.Held(presence, S.Of(of)),
              Defs.lacking.in(presence, name, at),
              Check.held(presence, S.Of(of),
                Check.read(of, Defs.given.in(S.sent(presence, of), name, at))))),
          Check.first(S.Of(rest), Check.read(rest, [at]))),
        Check.read(S.Row{name, says, presence, of, rest}, ats),
        (value, others), more,
        both_good(S.Held(presence, S.Of(of)), S.Of(rest),
          Check.after(S.Held(presence, S.Of(of)), Defs.repeated.in(name, at),
            Check.after(S.Held(presence, S.Of(of)),
              Defs.lacking.in(presence, name, at),
              Check.held(presence, S.Of(of),
                Check.read(of, Defs.given.in(S.sent(presence, of), name, at))))),
          Check.first(S.Of(rest), Check.read(rest, [at])), value, others,
          after_good(S.Held(presence, S.Of(of)), Defs.repeated.in(name, at),
            Check.after(S.Held(presence, S.Of(of)),
              Defs.lacking.in(presence, name, at),
              Check.held(presence, S.Of(of),
                Check.read(of, Defs.given.in(S.sent(presence, of), name, at)))), value,
            clean,
            after_good(S.Held(presence, S.Of(of)),
              Defs.lacking.in(presence, name, at),
              Check.held(presence, S.Of(of),
                Check.read(of, Defs.given.in(S.sent(presence, of), name, at))), value, bare,
              held_good(presence, S.Of(of), value,
                Check.read(of, Defs.given.in(S.sent(presence, of), name, at)),
                reads_good(of, Defs.given.in(S.sent(presence, of), name, at),
                  S.held(presence, S.Of(of), value), one)))),
          Equal.cong(Check.Read<List<&2, S.Of(rest)>>, Check.Read<S.Of(rest)>,
            xx => Check.first(S.Of(rest), xx), Check.read(rest, [at]),
            Check.Good{[others]}, reads_good(rest, [at], [others], left))),
        reads_good(S.Row{name, says, presence, of, rest}, ats, more, four))
