# proofs of laws/LeftOutIsNotNull.bend
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../laws/LeftOutIsNotNull.bend as Laws
import ../laws/defs/Nulls.bend as Nulls
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../src/facts.bend as Facts
import ../src/facts/bools.bend as Bools
import ../src/facts/reads.bend as Reading
import ../src/facts/map.bend as Map

# one value before no others: one that may be missing is one that is needed
law one_of:
  for -A: Data
  for one: Check.Read<A>
  {Check.perhaps(A, Check.cons(A, one, Check.Good{Nil{}}))
    == Nulls.sent(A, Check.first(A, Check.cons(A, one, Check.Good{Nil{}})))
    : Check.Read<Maybe<&2, A>>}

def one_of(A, one):
  match one:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

# the same, of the rest of a shape's values, which are none
law one_read:
  for +shape: S.Shape
  for -A: Data
  for one: Check.Read<A>
  for -more: Check.Read<List<&2, A>>
  for none: {more == Check.Good{Nil{}} : Check.Read<List<&2, A>>}
  {Check.perhaps(A, Check.cons(A, one, more)) == Nulls.sent(A, Check.first(A, Check.cons(A, one, more)))
    : Check.Read<Maybe<&2, A>>}

def one_read(shape, A, one, more, none):
  %Equal.sym(Check.Read<List<&2, A>>, more, Check.Good{Nil{}}, none) :
    {Check.perhaps(A, Check.cons(A, one, _)) == Nulls.sent(A, Check.first(A, Check.cons(A, one, _)))
      : Check.Read<Maybe<&2, A>>}
  one_of(A, one)

# a value that is read where it may be missing is as one that is needed
law read_sent:
  for +shape: S.Shape
  for +at: Check.At
  {Check.perhaps(S.Of(shape), Check.read(shape, [at]))
    == Nulls.sent(S.Of(shape), Check.first(S.Of(shape), Check.read(shape, [at])))
    : Check.Read<Maybe<&2, S.Of(shape)>>}

def read_sent(shape, at):
  match shape:
    case S.Str{}:
      one_of(String, Check.text(at))
    case S.One{names}:
      one_of(String, Check.one(names, at))
    case S.Formed{form}:
      one_of(String, Check.formed(form, at))
    case S.Whole{low, high}:
      one_of(U32, Check.whole(low, high, at))
    case S.Signed{low, high}:
      one_of(S.Of(S.Signed{low, high}), Check.signed(low, high, at))
    case S.Dec{}:
      one_of(S.Decimal, Check.decimal(at))
    case S.Flag{}:
      one_of(Bool, Check.flag(at))
    case S.Obj{}:
      one_of(Value.Json, Check.object(at))
    case S.Any{}:
      one_of(Value.Json, Check.Good{Check.value.of(at)})
    case S.Many{+of}:
      one_read(of, List<&2, S.Of(of)>,
        Check.after(List<&2, S.Of(of)>, Check.not.list(at), Check.read(of, Check.items(at))),
        Check.read(S.Many{of}, Nil{}), Reading.read_none(S.Many{of}))
    case S.Opt{+of}:
      one_read(of, Maybe<&2, S.Of(of)>, Check.perhaps(S.Of(of), Check.read(of, Check.unless.null(at))),
        Check.read(S.Opt{of}, Nil{}), Reading.read_none(S.Opt{of}))
    case S.Named{+name, +of}:
      one_read(of, S.Of(of), Check.first(S.Of(of), Check.read(of, [at])),
        Check.read(S.Named{name, of}, Nil{}), Reading.read_none(S.Named{name, of}))
    case S.Strict{+of}:
      one_read(of, S.Of(of),
        Check.strict(S.Of(of), Check.first(S.Of(of), Check.read(of, [at])), Declared.names(of), at),
        Check.read(S.Strict{of}, Nil{}), Reading.read_none(S.Strict{of}))
    case S.Dict{+of}:
      +members = {Json.members(Check.value.of(at)) : List<&2, Value.Member()>}
      one_read(S.Dict{of}, S.Of(S.Dict{of}),
        Check.map(S.Of(of), at, members, Check.read(of, Check.entries(members, Check.way.of(at)))),
        Check.read(S.Dict{of}, Nil{}), Reading.read_none(S.Dict{of}))
    case S.End{}:
      one_of(Unit, Check.after(Unit, Check.not.record(at), Check.Good{Unit{}}))
    case S.Row{+name, +says, +presence, +of, +rest}:
      +way = {Json.str(name) <> Check.way.of(at) : List<&2, Value.Json>}
      +got = Check.member(Check.value.of(at), name)
      one_read(rest, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Check.both(S.Held(presence, S.Of(of)), S.Of(rest),
          Check.own.once(S.Of(of), presence, way, name, got, at,
            Check.read(of, Check.given(S.sent(presence, of), way, got))),
          Check.first(S.Of(rest), Check.read(rest, [at]))),
        Check.read(S.Row{name, says, presence, of, rest}, Nil{}),
        Reading.read_none(S.Row{name, says, presence, of, rest}))

def Laws.left_out_none(shape, _way, _input):
  %Equal.sym(Check.Read<List<&2, S.Of(shape)>>, Check.read(shape, Nil{}), Check.Good{Nil{}},
      Reading.read_none(shape)) :
    {Check.after(Maybe<&2, S.Of(shape)>, Nil{}, Check.perhaps(S.Of(shape), _)) == Check.Good{None{}}
      : Check.Read<Maybe<&2, S.Of(shape)>>}
  {==}

def Laws.sent_is_needed(shape, way, value, _input):
  +at = {Check.At{way, value} : Check.At}
  +read = {Check.read(shape, [at]) : Check.Read<List<&2, S.Of(shape)>>}
  %Equal.sym(Check.Read<Maybe<&2, S.Of(shape)>>,
      Check.after(Maybe<&2, S.Of(shape)>, Nil{}, Check.perhaps(S.Of(shape), read)), Check.perhaps(S.Of(shape), read),
      Facts.items.after_none(Maybe<&2, S.Of(shape)>, Check.perhaps(S.Of(shape), read))) :
    {_ == Nulls.sent(S.Of(shape), Check.after(S.Of(shape), Nil{}, Check.first(S.Of(shape), read)))
      : Check.Read<Maybe<&2, S.Of(shape)>>}
  %Equal.sym(Check.Read<S.Of(shape)>,
      Check.after(S.Of(shape), Nil{}, Check.first(S.Of(shape), read)), Check.first(S.Of(shape), read),
      Facts.items.after_none(S.Of(shape), Check.first(S.Of(shape), read))) :
    {Check.perhaps(S.Of(shape), read) == Nulls.sent(S.Of(shape), _) : Check.Read<Maybe<&2, S.Of(shape)>>}
  read_sent(shape, at)

def Laws.schema_bare(_refs, _name, _says, _of):
  {==}

# something is told, and no value read, of one value that was refused
law refused_one:
  for -A: Data
  for one: Check.Read<A>
  for -more: Check.Read<List<&2, A>>
  for +told: {Nulls.refused(A, one) == True{} : Bool}
  for none: {more == Check.Good{Nil{}} : Check.Read<List<&2, A>>}
  {Nulls.refused(List<&2, A>, Check.cons(A, one, more)) == True{} : Bool}

def refused_one(A, one, more, told, none):
  match one:
    case Check.Good{value}:
      Empty.absurd({Nulls.refused(List<&2, A>, Check.cons(A, Check.Good{value}, more)) == True{} : Bool},
        Bools.impossible(told))
    case Check.Wrong{Nil{}}:
      Empty.absurd({Nulls.refused(List<&2, A>, Check.cons(A, Check.Wrong{Nil{}}, more)) == True{} : Bool},
        Bools.impossible(told))
    case Check.Wrong{Con{x, xs}}:
      %Equal.sym(Check.Read<List<&2, A>>, more, Check.Good{Nil{}}, none) :
        {Nulls.refused(List<&2, A>, Check.cons(A, Check.Wrong{x <> xs}, _)) == True{} : Bool}
      {==}

# one that is told of stays so before whatever else is read
law both_refused:
  for -A: Data
  for -B: Data
  for one: Check.Read<A>
  for two: Check.Read<B>
  for +told: {Nulls.refused(B, two) == True{} : Bool}
  {Nulls.refused(Sigma<&2, &2, A, _ => B>, Check.both(A, B, one, two)) == True{} : Bool}

def both_refused(A, B, one, two, told):
  match one two:
    case _ Check.Good{value}:
      Empty.absurd({Nulls.refused(Sigma<&2, &2, A, _ => B>, Check.both(A, B, one, Check.Good{value})) == True{} : Bool},
        Bools.impossible(told))
    case one Check.Wrong{Nil{}}:
      Empty.absurd({Nulls.refused(Sigma<&2, &2, A, _ => B>, Check.both(A, B, one, Check.Wrong{Nil{}})) == True{}
        : Bool},
        Bools.impossible(told))
    case Check.Good{_} Check.Wrong{Con{_, _}}:
      {==}
    case Check.Wrong{Nil{}} Check.Wrong{Con{_, _}}:
      {==}
    case Check.Wrong{Con{_, _}} Check.Wrong{Con{_, _}}:
      {==}

# the first of what is refused is
law first_refused:
  for -A: Data
  for got: Check.Read<List<&2, A>>
  for told: {Nulls.refused(List<&2, A>, got) == True{} : Bool}
  {Nulls.refused(A, Check.first(A, got)) == True{} : Bool}

def first_refused(A, got, told):
  match got:
    case Check.Good{values}:
      Empty.absurd({Nulls.refused(A, Check.first(A, Check.Good{values})) == True{} : Bool}, Bools.impossible(told))
    case Check.Wrong{Nil{}}:
      Empty.absurd({Nulls.refused(A, Check.first(A, Check.Wrong{Nil{}})) == True{} : Bool}, Bools.impossible(told))
    case Check.Wrong{Con{_, _}}:
      {==}

# and the one there may be
law perhaps_refused:
  for -A: Data
  for got: Check.Read<List<&2, A>>
  for told: {Nulls.refused(List<&2, A>, got) == True{} : Bool}
  {Nulls.refused(Maybe<&2, A>, Check.perhaps(A, got)) == True{} : Bool}

def perhaps_refused(A, got, told):
  match got:
    case Check.Good{values}:
      Empty.absurd({Nulls.refused(Maybe<&2, A>, Check.perhaps(A, Check.Good{values})) == True{} : Bool},
        Bools.impossible(told))
    case Check.Wrong{Nil{}}:
      Empty.absurd({Nulls.refused(Maybe<&2, A>, Check.perhaps(A, Check.Wrong{Nil{}})) == True{} : Bool},
        Bools.impossible(told))
    case Check.Wrong{Con{_, _}}:
      {==}

# a record takes no null
law record_takes:
  for +shape: S.Shape
  for +ok: {Declared.is_record(shape) == True{} : Bool}
  {Nulls.takes(shape) == False{} : Bool}

def record_takes(shape, ok):
  match shape:
    case S.End{}:
      {==}
    case S.Row{_, _, _, _, _}:
      {==}
    case S.Str{}:
      Empty.absurd({False{} == False{} : Bool}, Bools.impossible(ok))
    case S.One{_}:
      Empty.absurd({False{} == False{} : Bool}, Bools.impossible(ok))
    case S.Formed{_}:
      Empty.absurd({False{} == False{} : Bool}, Bools.impossible(ok))
    case S.Whole{_, _}:
      Empty.absurd({False{} == False{} : Bool}, Bools.impossible(ok))
    case S.Signed{_, _}:
      Empty.absurd({False{} == False{} : Bool}, Bools.impossible(ok))
    case S.Dec{}:
      Empty.absurd({False{} == False{} : Bool}, Bools.impossible(ok))
    case S.Flag{}:
      Empty.absurd({False{} == False{} : Bool}, Bools.impossible(ok))
    case S.Many{_}:
      Empty.absurd({False{} == False{} : Bool}, Bools.impossible(ok))
    case S.Opt{_}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(ok))
    case S.Named{_, of}:
      Empty.absurd({Nulls.takes(of) == False{} : Bool}, Bools.impossible(ok))
    case S.Strict{of}:
      Empty.absurd({Nulls.takes(of) == False{} : Bool}, Bools.impossible(ok))
    case S.Dict{of}:
      Empty.absurd({Nulls.takes(S.Dict{of}) == False{} : Bool}, Bools.impossible(ok))
    case S.Obj{}:
      Empty.absurd({False{} == False{} : Bool}, Bools.impossible(ok))
    case S.Any{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(ok))

# a null where a shape takes none is told of, in every record that is declared
# right
law null_told:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +takes: {Nulls.takes(shape) == False{} : Bool}
  for +proper: {Declared.proper(shape) == True{} : Bool}
  {Nulls.refused(List<&2, S.Of(shape)>, Check.read(shape, [Check.At{way, Value.JNull{}}])) == True{} : Bool}

def null_told(shape, way, takes, proper):
  match shape:
    case S.Str{}:
      {==}
    case S.One{names}:
      {==}
    case S.Formed{form}:
      {==}
    case S.Whole{low, high}:
      {==}
    case S.Signed{low, high}:
      {==}
    case S.Dec{}:
      {==}
    case S.Flag{}:
      {==}
    case S.Obj{}:
      {==}
    case S.Any{}:
      Empty.absurd({Nulls.refused(List<&2, Value.Json>, Check.read(S.Any{}, [Check.At{way, Value.JNull{}}])) == True{}
        : Bool}, Bools.impossible(Equal.sym(Bool, True{}, False{}, takes)))
    case S.Opt{+of}:
      Empty.absurd({Nulls.refused(List<&2, Maybe<&2, S.Of(of)>>,
        Check.read(S.Opt{of}, [Check.At{way, Value.JNull{}}])) == True{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, takes)))
    case S.End{}:
      {==}
    case S.Many{+of}:
      %Equal.sym(Check.Read<List<&2, S.Of(of)>>, Check.read(of, Nil{}), Check.Good{Nil{}}, Reading.read_none(of)) :
        {Nulls.refused(List<&2, List<&2, S.Of(of)>>, Check.cons(List<&2, S.Of(of)>,
          Check.after(List<&2, S.Of(of)>, Check.not.list(Check.At{way, Value.JNull{}}), _),
          Check.read(S.Many{of}, Nil{}))) == True{} : Bool}
      refused_one(List<&2, S.Of(of)>,
        Check.after(List<&2, S.Of(of)>, Check.not.list(Check.At{way, Value.JNull{}}), Check.Good{Nil{}}),
        Check.read(S.Many{of}, Nil{}), {==}, Reading.read_none(S.Many{of}))
    case S.Named{+name, +of}:
      refused_one(S.Of(of), Check.first(S.Of(of), Check.read(of, [Check.At{way, Value.JNull{}}])),
        Check.read(S.Named{name, of}, Nil{}),
        first_refused(S.Of(of), Check.read(of, [Check.At{way, Value.JNull{}}]),
          null_told(of, way, takes, proper)),
        Reading.read_none(S.Named{name, of}))
    case S.Strict{+of}:
      refused_one(S.Of(of), Check.first(S.Of(of), Check.read(of, [Check.At{way, Value.JNull{}}])),
        Check.read(S.Strict{of}, Nil{}),
        first_refused(S.Of(of), Check.read(of, [Check.At{way, Value.JNull{}}]),
          null_told(of, way, takes,
            Bools.right(Declared.is_record(of), Declared.proper(of), proper))),
        Reading.read_none(S.Strict{of}))
    case S.Dict{+of}:
      %Equal.sym(Check.Read<List<&2, S.Of(S.Dict{of})>>, Check.read(S.Dict{of}, [Check.At{way, Value.JNull{}}]),
          Check.Wrong{[Check.wrong("dict_type", way, "Input should be a valid dictionary", Value.JNull{}, Nil{})]},
          Map.not_object(of, way, Value.JNull{}, {==})) :
        {Nulls.refused(List<&2, S.Of(S.Dict{of})>, _) == True{} : Bool}
      {==}
    case S.Row{+name, +says, +presence, +of, +rest}:
      +at = {Check.At{way, Value.JNull{}} : Check.At}
      +record = {Bools.left(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest))),
        Bools.left(Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest)))),
          Bool.and(Declared.proper(of), Declared.proper(rest)), proper))
        : {Declared.is_record(rest) == True{} : Bool}}
      +under = {Bools.right(Declared.proper(of), Declared.proper(rest),
        Bools.right(Bool.and(Declared.is_record(rest), Bool.not(Declared.has(name, Declared.names(rest)))),
          Bool.and(Declared.proper(of), Declared.proper(rest)), proper))
        : {Declared.proper(rest) == True{} : Bool}}
      +one = {Check.own.once(S.Of(of), presence, Json.str(name) <> way, name,
        Check.member(Value.JNull{}, name), at,
        Check.read(of, Check.given(S.sent(presence, of), Json.str(name) <> way, Check.member(Value.JNull{}, name))))
        : Check.Read<S.Held(presence, S.Of(of))>}
      refused_one(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Check.both(S.Held(presence, S.Of(of)), S.Of(rest), one, Check.first(S.Of(rest), Check.read(rest, [at]))),
        Check.read(S.Row{name, says, presence, of, rest}, Nil{}),
        both_refused(S.Held(presence, S.Of(of)), S.Of(rest), one, Check.first(S.Of(rest), Check.read(rest, [at])),
          first_refused(S.Of(rest), Check.read(rest, [at]),
            null_told(rest, way, record_takes(rest, record), under))),
        Reading.read_none(S.Row{name, says, presence, of, rest}))

def Laws.null_refused(shape, way, _input, takes, proper):
  %Equal.sym(Check.Read<Maybe<&2, S.Of(shape)>>,
      Check.after(Maybe<&2, S.Of(shape)>, Nil{},
        Check.perhaps(S.Of(shape), Check.read(shape, [Check.At{way, Value.JNull{}}]))),
      Check.perhaps(S.Of(shape), Check.read(shape, [Check.At{way, Value.JNull{}}])),
      Facts.items.after_none(Maybe<&2, S.Of(shape)>,
        Check.perhaps(S.Of(shape), Check.read(shape, [Check.At{way, Value.JNull{}}])))) :
    {Nulls.refused(Maybe<&2, S.Of(shape)>, _) == True{} : Bool}
  perhaps_refused(S.Of(shape), Check.read(shape, [Check.At{way, Value.JNull{}}]), null_told(shape, way, takes, proper))
