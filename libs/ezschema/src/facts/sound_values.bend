# What is read of any shape fits it, or it is told what is wrong.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ./defs/reads.bend as Defs
import ./defs/values.bend as Values
import ../number.bend as N
import ../shape.bend as S
import ../check.bend as Check
import ../declared.bend as Declared
import ./bools.bend as Bools
import ./reads.bend as Reads
import ./rows.bend as Rows
import ./sound.bend as Sound
import ./sound_leaves.bend as Leaves
import ../form.bend as Form
import ../dict.bend as Dict
import ./dict.bend as Facts
import ./map.bend as Map

# whether values fit, as many as there was JSON for
def all_fit(  # noqa: L001 only proofs read it
  ats: List<&2, Check.At>,
  +shape: S.Shape,
  +values: List<&2, S.Of(shape)>
) -> Bool:
  Bool.and(Defs.as_many(S.Of(shape), ats, values), Values.fit(shape, values))

# no values fit
law fit_none:
  for +shape: S.Shape
  {Values.fit(shape, Nil{}) == True{} : Bool}

# by the cases of shape
def fit_none(shape):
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

# one more that fits, among as many
law one_more:
  for +many: Bool
  for +this: Bool
  for +others: Bool
  for +h1: {this == True{} : Bool}
  for +h2: {Bool.and(many, others) == True{} : Bool}
  {Bool.and(many, Bool.and(this, others)) == True{} : Bool}

# by rewriting one side into the other
def one_more(many, this, others, h1, h2):
  %Equal.sym(Bool, this, True{}, h1) :
    {Bool.and(many, Bool.and(_, others)) == True{} : Bool}
  h2

# --- a field ---

# an optional's value
law optional_sound:
  for +shape: S.Shape
  for +null: Bool
  for +at: Check.At
  for +got: Check.Read<List<&2, S.Of(shape)>>
  for +hh: {Defs.sound(List<&2, S.Of(shape)>, xx => all_fit(
    Bool.pick(List<&2, Check.At>, null, Nil{}, [at]), shape, xx), got)
    == True{} : Bool}
  {Defs.sound(Maybe<&2, S.Of(shape)>,
    xx => Values.fit(shape, S.some(S.Of(shape), xx)),
    Check.perhaps(S.Of(shape), got)) == True{} : Bool}

# from Sound.perhaps_sound and fit_none
def optional_sound(shape, null, at, got, hh):
  Sound.perhaps_sound(S.Of(shape),
    xx => Values.fit(shape, S.some(S.Of(shape), xx)),
    xx => Values.fit(shape, xx), null, at, got, hh, fit_none(shape),
    _xx => ee => ee)

# an optional field, by whether a null is its value
law optional_field:
  for +nullable: Bool
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +input: Value.Json
  for +ih: {Defs.sound(List<&2, S.Of(shape)>,
    xx => all_fit(Check.given(
      Bool.pick(S.Presence, nullable, S.Needed{}, S.Optional{}), way, got),
      shape, xx),
    Check.read(shape, Check.given(
      Bool.pick(S.Presence, nullable, S.Needed{}, S.Optional{}), way, got)))
    == True{} : Bool}
  {Defs.sound(Maybe<&2, S.Of(shape)>,
    xx => Defs.fit.held(S.Optional{}, shape, xx),
    Check.after(Maybe<&2, S.Of(shape)>, Nil{}, Check.perhaps(S.Of(shape),
      Check.read(shape, Check.given(
        Bool.pick(S.Presence, nullable, S.Needed{}, S.Optional{}), way, got)))))
    == True{} : Bool}

# by the cases of nullable and got
def optional_field(nullable, shape, way, got, input, ih):
  match nullable got:
    case True{} None{}:
      +at = {Check.At{way, input} : Check.At}
      Sound.after_sound(Maybe<&2, S.Of(shape)>,
        xx => Defs.fit.held(S.Optional{}, shape, xx), Nil{},
        Check.perhaps(S.Of(shape), Check.read(shape, Nil{})),
        optional_sound(shape, True{}, at, Check.read(shape, Nil{}), ih))
    case False{} None{}:
      +at = {Check.At{way, input} : Check.At}
      Sound.after_sound(Maybe<&2, S.Of(shape)>,
        xx => Defs.fit.held(S.Optional{}, shape, xx), Nil{},
        Check.perhaps(S.Of(shape), Check.read(shape, Nil{})),
        optional_sound(shape, True{}, at, Check.read(shape, Nil{}), ih))
    case True{} Some{+value}:
      +at = {Check.At{way, value} : Check.At}
      Sound.after_sound(Maybe<&2, S.Of(shape)>,
        xx => Defs.fit.held(S.Optional{}, shape, xx), Nil{},
        Check.perhaps(S.Of(shape), Check.read(shape, [at])),
        optional_sound(shape, False{}, at, Check.read(shape, [at]), ih))
    case False{} Some{+value}:
      +at = {Check.At{way, value} : Check.At}
      Sound.after_sound(Maybe<&2, S.Of(shape)>,
        xx => Defs.fit.held(S.Optional{}, shape, xx), Nil{},
        Check.perhaps(S.Of(shape), Check.read(shape, Check.unless.null(at))),
        optional_sound(shape, Check.is_null(value), at,
          Check.read(shape, Check.unless.null(at)), ih))

# a field's value, by what was given for it: `ih` is what is read of that
law field_sound:
  for +presence: S.Presence
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +input: Value.Json
  for +ih: {Defs.sound(List<&2, S.Of(shape)>,
    xx => all_fit(Check.given(S.sent(presence, shape), way, got), shape, xx),
    Check.read(shape, Check.given(S.sent(presence, shape), way, got)))
    == True{} : Bool}
  {Defs.sound(S.Held(presence, S.Of(shape)),
    xx => Defs.fit.held(presence, shape, xx),
    Check.field(presence, shape, way, got, input)) == True{} : Bool}

# by the cases of presence and got
def field_sound(presence, shape, way, got, input, ih):
  match presence got:
    case S.Optional{} _:
      optional_field(S.nullable(shape), shape, way, got, input, ih)
    case S.Omittable{} None{}:
      +at = {Check.At{way, input} : Check.At}
      Sound.after_sound(Maybe<&2, S.Of(shape)>,
        xx => Defs.fit.held(S.Omittable{}, shape, xx), Nil{},
        Check.perhaps(S.Of(shape), Check.read(shape, Nil{})),
        optional_sound(shape, True{}, at, Check.read(shape, Nil{}), ih))
    case S.Omittable{} Some{+value}:
      +at = {Check.At{way, value} : Check.At}
      Sound.after_sound(Maybe<&2, S.Of(shape)>,
        xx => Defs.fit.held(S.Omittable{}, shape, xx), Nil{},
        Check.perhaps(S.Of(shape), Check.read(shape, [at])),
        optional_sound(shape, False{}, at, Check.read(shape, [at]), ih))
    case S.Needed{} None{}:
      Sound.after_told(S.Of(shape), xx => Defs.fit.held(S.Needed{}, shape, xx),
        [Check.missing(way, input)],
        Check.first(S.Of(shape), Check.read(shape, Nil{})), {==})
    case S.Needed{} Some{+value}:
      +at = {Check.At{way, value} : Check.At}
      Sound.after_sound(S.Of(shape), xx => Defs.fit.held(S.Needed{}, shape, xx),
        Nil{}, Check.first(S.Of(shape), Check.read(shape, [at])),
        Sound.first_sound(S.Of(shape),
          xx => Defs.fit.held(S.Needed{}, shape, xx),
          xx => Values.fit(shape, xx), at, Check.read(shape, [at]), ih,
          _xx => ee => ee))
    case S.Or{+other} None{}:
      +at = {Check.At{way, other} : Check.At}
      Sound.after_sound(S.Of(shape),
        xx => Defs.fit.held(S.Or{other}, shape, xx), Nil{},
        Check.first(S.Of(shape), Check.read(shape, [at])),
        Sound.first_sound(S.Of(shape),
          xx => Defs.fit.held(S.Or{other}, shape, xx),
          xx => Values.fit(shape, xx), at, Check.read(shape, [at]), ih,
          _xx => ee => ee))
    case S.Or{+other} Some{+value}:
      +at = {Check.At{way, value} : Check.At}
      Sound.after_sound(S.Of(shape),
        xx => Defs.fit.held(S.Or{other}, shape, xx), Nil{},
        Check.first(S.Of(shape), Check.read(shape, [at])),
        Sound.first_sound(S.Of(shape),
          xx => Defs.fit.held(S.Or{other}, shape, xx),
          xx => Values.fit(shape, xx), at, Check.read(shape, [at]), ih,
          _xx => ee => ee))

# --- what is no record ---

# nothing is read, and it is told
def refused(-A: Data, got: Check.Read<A>) -> Bool:  # noqa: L001 only proofs read it
  Defs.sound(A, _xx => False{}, got)

# when it is so of the only one, it is of all
law refused_first:
  for -A: Data
  for +got: Check.Read<A>
  for +hh: {refused(A, got) == True{} : Bool}
  {refused(A, Check.first(A, Check.cons(A, got, Check.Good{Nil{}}))) == True{}
    : Bool}

# by the cases of got, with Bools.impossible
def refused_first(A, got, hh):
  match got:
    case Check.Good{+value}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
    case Check.Wrong{_}:
      hh

# or of the second of two
law refused_both:
  for -A: Data
  for -B: Data
  for -ok: Sigma<&2, &2, A, _ => B> -> Bool
  for +one: Check.Read<A>
  for +two: Check.Read<B>
  for +hh: {refused(B, two) == True{} : Bool}
  {Defs.sound(Sigma<&2, &2, A, _ => B>, ok, Check.both(A, B, one, two))
    == True{} : Bool}

# by the cases of one and two, with Bools.impossible and Sound.told_after
def refused_both(A, B, ok, one, two, hh):
  match one two:
    case Check.Good{+xx} Check.Good{+yy}:
      Empty.absurd({ok((xx, yy)) == True{} : Bool}, Bools.impossible(hh))
    case Check.Wrong{+errors} Check.Good{_}:
      Empty.absurd({Defs.told(errors) == True{} : Bool}, Bools.impossible(hh))
    case Check.Good{_} Check.Wrong{_}:
      hh
    case Check.Wrong{+xs} Check.Wrong{+ys}:
      Sound.told_after(xs, ys, hh)

# of what is no object, no record is read
law no_record:
  for +shape: S.Shape
  for +at: Check.At
  for +record: {Declared.is_record(shape) == True{} : Bool}
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +hh: {Json.is_obj(Check.value.of(at)) == False{} : Bool}
  {refused(S.Of(shape), Check.first(S.Of(shape), Check.read(shape, [at])))
    == True{} : Bool}

# by induction on shape and at
def no_record(shape, at, record, proper, hh):
  match shape at:
    case S.Str{} +at:
      Empty.absurd({refused(S.Of(S.Str{}),
        Check.first(S.Of(S.Str{}), Check.read(S.Str{}, [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.One{+names} +at:
      Empty.absurd({refused(S.Of(S.One{names}),
        Check.first(S.Of(S.One{names}), Check.read(S.One{names}, [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Formed{+form} +at:
      Empty.absurd({refused(S.Of(S.Formed{form}),
        Check.first(S.Of(S.Formed{form}), Check.read(S.Formed{form}, [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Whole{+low, +high} +at:
      Empty.absurd({refused(S.Of(S.Whole{low, high}),
        Check.first(S.Of(S.Whole{low, high}), Check.read(S.Whole{low, high},
          [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Signed{+low, +high} +at:
      Empty.absurd({refused(S.Of(S.Signed{low, high}),
        Check.first(S.Of(S.Signed{low, high}), Check.read(S.Signed{low, high},
          [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Dec{} +at:
      Empty.absurd({refused(S.Of(S.Dec{}),
        Check.first(S.Of(S.Dec{}), Check.read(S.Dec{}, [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Flag{} +at:
      Empty.absurd({refused(S.Of(S.Flag{}),
        Check.first(S.Of(S.Flag{}), Check.read(S.Flag{}, [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Many{+of} +at:
      Empty.absurd({refused(S.Of(S.Many{of}),
        Check.first(S.Of(S.Many{of}), Check.read(S.Many{of}, [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Opt{+of} +at:
      Empty.absurd({refused(S.Of(S.Opt{of}),
        Check.first(S.Of(S.Opt{of}), Check.read(S.Opt{of}, [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Named{+label, +of} +at:
      Empty.absurd({refused(S.Of(S.Named{label, of}),
        Check.first(S.Of(S.Named{label, of}), Check.read(S.Named{label, of},
          [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Strict{+of} +at:
      Empty.absurd({refused(S.Of(S.Strict{of}),
        Check.first(S.Of(S.Strict{of}), Check.read(S.Strict{of},
          [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Dict{+of} +at:
      Empty.absurd({refused(S.Of(S.Dict{of}),
        Check.first(S.Of(S.Dict{of}), Check.read(S.Dict{of}, [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Obj{} +at:
      Empty.absurd({refused(S.Of(S.Obj{}),
        Check.first(S.Of(S.Obj{}), Check.read(S.Obj{}, [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.Any{} +at:
      Empty.absurd({refused(S.Of(S.Any{}),
        Check.first(S.Of(S.Any{}), Check.read(S.Any{}, [at])))
        == True{} : Bool}, Bools.impossible(record))
    case S.End{} Check.At{+way, +value}:
      +at = {Check.At{way, value} : Check.At}
      refused_first(Unit, Check.after(Unit, Check.not.record(at),
        Check.Good{Unit{}}), Equal.cong(Bool, Bool,
          xx => refused(Unit, Check.after(Unit,
            Check.none.if(xx, _u => Check.no.record(at)),
            Check.Good{Unit{}})), Json.is_obj(value), False{}, hh))
    case S.Row{+name, +says, +presence, +of, +rest} +at:
      +one = {Check.after(S.Held(presence, S.Of(of)),
        Defs.repeated.in(name, at),
        Check.after(S.Held(presence, S.Of(of)),
          Defs.lacking.in(presence, name, at),
          Check.held(presence, S.Of(of),
            Check.read(of, Defs.given.in(S.sent(presence, of), name, at)))))
        : Check.Read<S.Held(presence, S.Of(of))>}
      +two = {Check.first(S.Of(rest), Check.read(rest, [at]))
        : Check.Read<S.Of(rest)>}
      refused_first(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Check.both(S.Held(presence, S.Of(of)), S.Of(rest), one, two),
        refused_both(S.Held(presence, S.Of(of)), S.Of(rest), _xx => False{},
          one, two, no_record(rest, at, Rows.record(name, of, rest, proper),
            Rows.proper(name, of, rest, proper), hh)))

# --- every value ---

# whether a record's first field and the others fit
def pair_fits(  # noqa: L001 only proofs read it
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  value: Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>
) -> Bool:
  match value:
    case Tuple{one, others}:
      Bool.and(Defs.fit.held(presence, of, one), Values.fit(rest, [others]))

# one more number that is one, among as many
law decimal_more:
  for +at: Check.At
  for +ats: List<&2, Check.At>
  for +xx: S.Decimal
  for +xs: List<&2, S.Decimal>
  for +e1: {Leaves.is_number(xx) == True{} : Bool}
  for +e2: {all_fit(ats, S.Dec{}, xs) == True{} : Bool}
  {all_fit(at <> ats, S.Dec{}, xx <> xs) == True{} : Bool}

# by the cases of xx, with one_more
def decimal_more(at, ats, xx, xs, e1, e2):
  match xx:
    case S.Decimal{+digits}:
      one_more(Defs.as_many(S.Decimal, ats, xs), Value.num.ok(digits),
        Values.fit(S.Dec{}, xs), e1, e2)

# one more record that fits, among as many
law pair_more:
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +of: S.Shape
  for +rest: S.Shape
  for +at: Check.At
  for +ats: List<&2, Check.At>
  for +xx: Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>
  for +xs: List<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)),
    _ => S.Of(rest)>>
  for +e1: {pair_fits(presence, of, rest, xx) == True{} : Bool}
  for +e2: {all_fit(ats, S.Row{name, says, presence, of, rest}, xs) == True{}
    : Bool}
  {all_fit(at <> ats, S.Row{name, says, presence, of, rest}, xx <> xs)
    == True{} : Bool}

# by the cases of xx, with one_more
def pair_more(name, says, presence, of, rest, at, ats, xx, xs, e1, e2):
  match xx:
    case Tuple{+one, +others}:
      one_more(Defs.as_many(
          Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, ats, xs),
        Bool.and(Defs.fit.held(presence, of, one), Values.fit(rest, [others])),
        Values.fit(S.Row{name, says, presence, of, rest}, xs), e1, e2)

# what fits and is as many fits
law only_fit:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +got: Check.Read<List<&2, S.Of(shape)>>
  for +hh: {Defs.sound(List<&2, S.Of(shape)>, xx => all_fit(ats, shape, xx),
    got) == True{} : Bool}
  {Defs.sound(List<&2, S.Of(shape)>, xx => Values.fit(shape, xx), got)
    == True{} : Bool}

# by the cases of got, with Bools.right
def only_fit(shape, ats, got, hh):
  match got:
    case Check.Good{+values}:
      Bools.right(Defs.as_many(S.Of(shape), ats, values),
        Values.fit(shape, values), hh)
    case Check.Wrong{_}:
      hh

# more told beside what is sound leaves it so
law after_sound:
  for -A: Data
  for ok: A -> Bool
  for +errors: List<&2, Value.Json>
  for +got: Check.Read<A>
  for +hh: {Defs.sound(A, ok, got) == True{} : Bool}
  {Defs.sound(A, ok, Check.after(A, errors, got)) == True{} : Bool}

# by the cases of errors and got
def after_sound(A, ok, errors, got, hh):
  match errors got:
    case Nil{} Check.Good{_}:
      hh
    case Nil{} Check.Wrong{_}:
      hh
    case Con{_, _} Check.Good{_}:
      {==}
    case Con{_, _} Check.Wrong{_}:
      {==}

# a record's first field and the others
law row_sound:
  for +name: String
  for +presence: S.Presence
  for +of: S.Shape
  for +rest: S.Shape
  for +at: Check.At
  for +record: {Declared.is_record(rest) == True{} : Bool}
  for +proper: {Declared.proper(rest) == True{} : Bool}
  for +isobj: Bool
  for +twice: List<&2, Value.Json>
  for +ee: {Json.is_obj(Check.value.of(at)) == isobj : Bool}
  for +h1: {Defs.sound(List<&2, S.Of(of)>,
    xx => all_fit(Defs.given.in(S.sent(presence, of), name, at), of, xx),
    Check.read(of, Defs.given.in(S.sent(presence, of), name, at))) == True{} : Bool}
  for +h2: {Defs.sound(List<&2, S.Of(rest)>, xx => all_fit([at], rest, xx),
    Check.read(rest, [at])) == True{} : Bool}
  {Defs.sound(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
    xx => pair_fits(presence, of, rest, xx),
    Check.both(S.Held(presence, S.Of(of)), S.Of(rest),
      Check.after(S.Held(presence, S.Of(of)), twice,
        Check.after(S.Held(presence, S.Of(of)),
          Bool.pick(List<&2, Value.Json>, isobj, Check.lacking(presence,
            Json.str(name) <> Check.way.of(at),
            Check.member(Check.value.of(at), name), Check.value.of(at)), Nil{}),
          Check.held(presence, S.Of(of),
            Check.read(of, Defs.given.in(S.sent(presence, of), name, at))))),
      Check.first(S.Of(rest), Check.read(rest, [at])))) == True{} : Bool}

# by the cases of isobj
def row_sound(
  name,
  presence,
  of,
  rest,
  at,
  record,
  proper,
  isobj,
  twice,
  ee,
  h1,
  h2
):
  match isobj:
    case False{}:
      refused_both(S.Held(presence, S.Of(of)), S.Of(rest),
        xx => pair_fits(presence, of, rest, xx),
        Check.after(S.Held(presence, S.Of(of)), twice,
          Check.after(S.Held(presence, S.Of(of)), Nil{},
            Check.held(presence, S.Of(of),
              Check.read(of, Defs.given.in(S.sent(presence, of), name, at))))),
        Check.first(S.Of(rest), Check.read(rest, [at])),
        no_record(rest, at, record, proper, ee))
    case True{}:
      Sound.both_sound(S.Held(presence, S.Of(of)), S.Of(rest),
        xx => Defs.fit.held(presence, of, xx), xx => Values.fit(rest, [xx]),
        xx => pair_fits(presence, of, rest, xx),
        Check.after(S.Held(presence, S.Of(of)), twice,
          Check.field(presence, of, Json.str(name) <> Check.way.of(at),
            Check.member(Check.value.of(at), name), Check.value.of(at))),
        Check.first(S.Of(rest), Check.read(rest, [at])),
        after_sound(S.Held(presence, S.Of(of)),
          xx => Defs.fit.held(presence, of, xx), twice,
          Check.field(presence, of, Json.str(name) <> Check.way.of(at),
            Check.member(Check.value.of(at), name), Check.value.of(at)),
          field_sound(presence, of, Json.str(name) <> Check.way.of(at),
            Check.member(Check.value.of(at), name), Check.value.of(at), h1)),
        Sound.first_sound(S.Of(rest), xx => Values.fit(rest, [xx]),
          xx => Values.fit(rest, xx), at, Check.read(rest, [at]), h2,
          _xx => ee => ee),
        xx => yy => e1 => e2 => Leaves.so_both(
          Defs.fit.held(presence, of, xx), Values.fit(rest, [yy]), e1, e2))

# a strict record that is read was read so, and what is wrong with it is told
law strict_sound:
  for -A: Data
  for -pa: A -> Bool
  for +got: Check.Read<A>
  for +names: List<&2, String>
  for +at: Check.At
  for +hh: {Defs.sound(A, pa, got) == True{} : Bool}
  {Defs.sound(A, pa, Check.strict(A, got, names, at)) == True{} : Bool}

# by the cases of got and the errors beside it
def also_sound(
  -A: Data,
  -pa: A -> Bool,
  got: Check.Read<A>,
  errors: List<&2, Value.Json>,
  +hh: {Defs.sound(A, pa, got) == True{} : Bool}
) -> {Defs.sound(A, pa, Check.also(A, got, errors)) == True{} : Bool}:
  match got errors:
    case got Nil{}:
      hh
    case Check.Good{_} Con{_, _}:
      {==}
    case Check.Wrong{Nil{}} Con{_, _}:
      {==}
    case Check.Wrong{Con{_, _}} Con{_, _}:
      {==}

# by the cases of what is known, with also_sound
def strict_sound.on(
  -A: Data,
  -pa: A -> Bool,
  none: Bool,
  got: Check.Read<A>,
  +value: Value.Json,
  +names: List<&2, String>,
  +way: List<&2, Value.Json>,
  +hh: {Defs.sound(A, pa, got) == True{} : Bool}
) -> {Defs.sound(A, pa, Check.strict.on(A, none, got, value, names, way)) == True{} : Bool}:
  match none:
    case True{}:
      hh
    case False{}:
      also_sound(A, pa, got, Check.strays(value, names, way), hh)

# by strict_sound.on
def strict_sound(A, pa, got, names, at, hh):
  match at:
    case Check.At{+way, +value}:
      strict_sound.on(A, pa, Check.known(value, names), got, value, names, way, hh)

# --- a map ---

# whether one map fits
def map_fits(+of: S.Shape, +value: List<&2, S.Named.value(S.Of(of))>) -> Bool:  # noqa: L001 only proofs read it
  Bool.and(Declared.distinct(S.keys(S.Of(of), value)), Values.fit(of, S.items(S.Of(of), value)))

# with something to tell beside it, something is told
def also_told(
  -A: Data,
  -pa: A -> Bool,
  got: Check.Read<A>,
  +error: Value.Json,
  +errors: List<&2, Value.Json>
) -> {Defs.sound(A, pa, Check.also(A, got, error <> errors)) == True{} : Bool}:
  match got:
    case Check.Good{_}:
      {==}
    case Check.Wrong{Nil{}}:
      {==}
    case Check.Wrong{Con{_, _}}:
      {==}

# these names and values are those of the members
def Taken(  # noqa: L001 only proofs read it
  of: S.Shape,
  zipped: List<&2, S.Named.value(S.Of(of))>,
  names: List<&2, String>,
  values: List<&2, S.Of(of)>
) -> Type:
  {S.keys(S.Of(of), zipped) == names : List<&2, String>} & {S.items(S.Of(of), zipped) == values : List<&2, S.Of(of)>}

# names that are the keys and values that are the items fit, when the names
# come once and the values fit
def zipped_fits(
  +of: S.Shape,
  +names: List<&2, String>,
  +values: List<&2, S.Of(of)>,
  +zipped: List<&2, S.Named.value(S.Of(of))>,
  +once: {Declared.distinct(names) == True{} : Bool},
  +fits: {Values.fit(of, values) == True{} : Bool},
  got: Taken(of, zipped, names, values)
) -> {map_fits(of, zipped) == True{} : Bool}:
  (keys, items) = got
  %Equal.sym(List<&2, String>, S.keys(S.Of(of), zipped), names, keys) :
    {Bool.and(Declared.distinct(_), Values.fit(of, S.items(S.Of(of), zipped))) == True{} : Bool}
  %Equal.sym(List<&2, S.Of(of)>, S.items(S.Of(of), zipped), values, items) :
    {Bool.and(Declared.distinct(names), Values.fit(of, _)) == True{} : Bool}
  Bools.both(Declared.distinct(names), Values.fit(of, values), once, fits)

# the value of an object with no name twice, by what was told on the way to it
# and what was read of its members
def named_sound(
  +of: S.Shape,
  +members: List<&2, Value.Member()>,
  +way: List<&2, Value.Json>,
  +got: Check.Read<List<&2, S.Of(of)>>,
  +errors: List<&2, Value.Json>,
  +once: {Declared.distinct(S.keys(Value.Json, members)) == True{} : Bool},
  +hh: {Defs.sound(List<&2, S.Of(of)>, xs => all_fit(Check.entries(members, way), of, xs), got) == True{} : Bool}
) -> {Defs.sound(S.Of(S.Dict{of}), xx => map_fits(of, xx),
    Check.after(S.Of(S.Dict{of}), errors, Check.named.values(S.Of(of), S.keys(Value.Json, members), got)))
  == True{} : Bool}:
  match got errors:
    case Check.Good{+values} Nil{}:
      +ats = {Check.entries(members, way) : List<&2, Check.At>}
      +many = Bools.left(Defs.as_many(S.Of(of), ats, values), Values.fit(of, values), hh)
      zipped_fits(of, S.keys(Value.Json, members), values,
        S.zip(S.Of(of), S.keys(Value.Json, members), values), once,
        Bools.right(Defs.as_many(S.Of(of), ats, values), Values.fit(of, values), hh),
        Map.zip_whole(S.Of(of), members, values, way, many))
    case Check.Wrong{_} Nil{}:
      hh
    case Check.Good{_} Con{_, _}:
      {==}
    case Check.Wrong{Nil{}} Con{_, _}:
      {==}
    case Check.Wrong{Con{_, _}} Con{_, _}:
      {==}

# by whether a name came twice
def twice_sound(
  +of: S.Shape,
  +members: List<&2, Value.Member()>,
  +way: List<&2, Value.Json>,
  +got: Check.Read<List<&2, S.Of(of)>>,
  +errors: List<&2, Value.Json>,
  twice: List<&2, Value.Member()>,
  +same: {Dict.twice(members) == twice : List<&2, Value.Member()>},
  +hh: {Defs.sound(List<&2, S.Of(of)>, xs => all_fit(Check.entries(members, way), of, xs), got) == True{} : Bool}
) -> {Defs.sound(S.Of(S.Dict{of}), xx => map_fits(of, xx),
    Check.also(S.Of(S.Dict{of}), Check.after(S.Of(S.Dict{of}), errors,
      Check.named.values(S.Of(of), S.keys(Value.Json, members), got)), Check.doubled(twice, way)))
  == True{} : Bool}:
  match twice:
    case Nil{}:
      also_sound(S.Of(S.Dict{of}), xx => map_fits(of, xx),
        Check.after(S.Of(S.Dict{of}), errors,
          Check.named.values(S.Of(of), S.keys(Value.Json, members), got)), [],
        named_sound(of, members, way, got, errors, Facts.seconds.once(members, same), hh))
    case Con{Tuple{+name, +value}, +others}:
      also_told(S.Of(S.Dict{of}), xx => map_fits(of, xx),
        Check.after(S.Of(S.Dict{of}), errors,
          Check.named.values(S.Of(of), S.keys(Value.Json, members), got)),
        Check.wrong("duplicate_forbidden", Json.str(name) <> way, "Duplicate inputs are not permitted", value, Nil{}),
        Check.doubled(others, way))

# whether what was read of a map's members is sound
def entries_sound(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +members: List<&2, Value.Member()>,
  way: List<&2, Value.Json>,
  got: Check.Read<List<&2, S.Of(of)>>
) -> Bool:
  Defs.sound(List<&2, S.Of(of)>, xs => all_fit(Check.entries(members, way), of, xs), got)

# what a map reads fits, or something is told
def map_sound(
  +of: S.Shape,
  at: Check.At,
  +members: List<&2, Value.Member()>,
  +got: Check.Read<List<&2, S.Of(of)>>,
  +hh: {entries_sound(of, members, Check.way.of(at), got) == True{} : Bool}
) -> {Defs.sound(S.Of(S.Dict{of}), xx => map_fits(of, xx), Check.map(S.Of(of), at, members, got))
  == True{} : Bool}:
  match at:
    case Check.At{+way, +value}:
      twice_sound(of, members, way, got, Check.not.map(Check.At{way, value}), Dict.twice(members), {==}, hh)

# whatever is read fits, as many as there is JSON for; else something is told
law read_sound:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  {Defs.sound(List<&2, S.Of(shape)>, xx => all_fit(ats, shape, xx),
    Check.read(shape, ats)) == True{} : Bool}

# by induction on shape and ats
def read_sound(shape, ats, proper):
  match shape ats:
    case shape Nil{}:
      %Equal.sym(Check.Read<List<&2, S.Of(shape)>>, Check.read(shape, Nil{}),
        Check.Good{Nil{}}, Reads.read_none(shape)) :
        {Defs.sound(List<&2, S.Of(shape)>, xx => all_fit(Nil{}, shape, xx), _)
          == True{} : Bool}
      fit_none(shape)
    case S.Str{} Con{+at, +ats}:
      Sound.cons_sound(String, xx => Leaves.any(String, xx), xs => all_fit(ats,
        S.Str{}, xs),
        xs => all_fit(at <> ats, S.Str{}, xs), Check.text(at),
        Check.read(S.Str{}, ats),
        Leaves.text_sound(at),
        read_sound(S.Str{}, ats, proper),
        _xx => _xs => _e1 => e2 => e2)
    case S.One{+names} Con{+at, +ats}:
      Sound.cons_sound(String, xx => List.contains(~String, ~String.eq, names,
        xx), xs => all_fit(ats, S.One{names}, xs),
        xs => all_fit(at <> ats, S.One{names}, xs), Check.one(names, at),
        Check.read(S.One{names}, ats),
        Leaves.one_sound(names, at),
        read_sound(S.One{names}, ats, proper),
        xx => xs => e1 => e2 => one_more(Defs.as_many(String, ats, xs),
          List.contains(~String, ~String.eq, names, xx),
            Values.fit(S.One{names}, xs), e1, e2))
    case S.Formed{+form} Con{+at, +ats}:
      Sound.cons_sound(String, xx => Form.holds(form,
        xx), xs => all_fit(ats, S.Formed{form}, xs),
        xs => all_fit(at <> ats, S.Formed{form}, xs), Check.formed(form, at),
        Check.read(S.Formed{form}, ats),
        Leaves.formed_sound(form, at),
        read_sound(S.Formed{form}, ats, proper),
        xx => xs => e1 => e2 => one_more(Defs.as_many(String, ats, xs),
          Form.holds(form, xx),
            Values.fit(S.Formed{form}, xs), e1, e2))
    case S.Whole{+low, +high} Con{+at, +ats}:
      Sound.cons_sound(U32, xx => Leaves.in_bounds(low, high, xx),
        xs => all_fit(ats, S.Whole{low, high}, xs),
        xs => all_fit(at <> ats, S.Whole{low, high}, xs), Check.whole(low, high,
          at),
        Check.read(S.Whole{low, high}, ats),
        Leaves.whole_sound(low, high, at),
        read_sound(S.Whole{low, high}, ats, proper),
        xx => xs => e1 => e2 => one_more(Defs.as_many(U32, ats, xs),
          Leaves.in_bounds(low, high, xx), Values.fit(S.Whole{low, high}, xs),
            e1, e2))
    case S.Signed{+low, +high} Con{+at, +ats}:
      Sound.cons_sound(N.Int, xx => Leaves.within(low, high, xx),
        xs => all_fit(ats, S.Signed{low, high}, xs),
        xs => all_fit(at <> ats, S.Signed{low, high}, xs), Check.signed(low,
          high, at),
        Check.read(S.Signed{low, high}, ats),
        Leaves.signed_sound(low, high, at),
        read_sound(S.Signed{low, high}, ats, proper),
        xx => xs => e1 => e2 => one_more(Defs.as_many(N.Int, ats, xs),
          Leaves.within(low, high, xx), Values.fit(S.Signed{low, high}, xs), e1,
            e2))
    case S.Dec{} Con{+at, +ats}:
      Sound.cons_sound(S.Decimal, xx => Leaves.is_number(xx), xs => all_fit(ats,
        S.Dec{}, xs),
        xs => all_fit(at <> ats, S.Dec{}, xs), Check.decimal(at),
        Check.read(S.Dec{}, ats),
        Leaves.decimal_sound(at),
        read_sound(S.Dec{}, ats, proper),
        xx => xs => e1 => e2 => decimal_more(at, ats, xx, xs, e1, e2))
    case S.Flag{} Con{+at, +ats}:
      Sound.cons_sound(Bool, xx => Leaves.any(Bool, xx), xs => all_fit(ats,
        S.Flag{}, xs),
        xs => all_fit(at <> ats, S.Flag{}, xs), Check.flag(at),
        Check.read(S.Flag{}, ats),
        Leaves.flag_sound(at),
        read_sound(S.Flag{}, ats, proper),
        _xx => _xs => _e1 => e2 => e2)
    case S.Obj{} Con{+at, +ats}:
      Sound.cons_sound(Value.Json, xx => Json.is_obj(xx), xs => all_fit(ats,
        S.Obj{}, xs),
        xs => all_fit(at <> ats, S.Obj{}, xs), Check.object(at),
        Check.read(S.Obj{}, ats),
        Leaves.object_sound(at),
        read_sound(S.Obj{}, ats, proper),
        xx => xs => e1 => e2 => one_more(Defs.as_many(Value.Json, ats, xs),
          Json.is_obj(xx), Values.fit(S.Obj{}, xs), e1, e2))
    case S.Any{} Con{+at, +ats}:
      Sound.cons_sound(Value.Json, xx => Leaves.any(Value.Json, xx),
        xs => all_fit(ats, S.Any{}, xs),
        xs => all_fit(at <> ats, S.Any{}, xs), Check.Good{Check.value.of(at)},
        Check.read(S.Any{}, ats),
        {==},
        read_sound(S.Any{}, ats, proper),
        _xx => _xs => _e1 => e2 => e2)
    case S.Many{+of} Con{+at, +ats}:
      Sound.cons_sound(List<&2, S.Of(of)>, xx => Values.fit(of, xx),
        xs => all_fit(ats, S.Many{of}, xs),
        xs => all_fit(at <> ats, S.Many{of}, xs),
          Check.after(List<&2, S.Of(of)>, Check.not.list(at),
          Check.read(of, Check.items(at))),
        Check.read(S.Many{of}, ats),
        Sound.after_sound(List<&2, S.Of(of)>, xx => Values.fit(of, xx),
          Check.not.list(at), Check.read(of, Check.items(at)),
          only_fit(of, Check.items(at), Check.read(of, Check.items(at)),
            read_sound(of, Check.items(at), proper))),
        read_sound(S.Many{of}, ats, proper),
        xx => xs => e1 => e2 => one_more(Defs.as_many(List<&2, S.Of(of)>, ats,
          xs),
          Values.fit(of, xx), Values.fit(S.Many{of}, xs), e1, e2))
    case S.Opt{+of} Con{+at, +ats}:
      Sound.cons_sound(Maybe<&2, S.Of(of)>, xx => Values.fit(of,
        S.some(S.Of(of), xx)), xs => all_fit(ats, S.Opt{of}, xs),
        xs => all_fit(at <> ats, S.Opt{of}, xs), Check.perhaps(S.Of(of),
          Check.read(of, Check.unless.null(at))),
        Check.read(S.Opt{of}, ats),
        optional_sound(of, Check.is_null(Check.value.of(at)), at,
          Check.read(of, Check.unless.null(at)),
          read_sound(of, Check.unless.null(at), proper)),
        read_sound(S.Opt{of}, ats, proper),
        xx => xs => e1 => e2 => one_more(Defs.as_many(Maybe<&2, S.Of(of)>, ats,
          xs),
          Values.fit(of, S.some(S.Of(of), xx)), Values.fit(S.Opt{of}, xs), e1,
            e2))
    case S.Named{+name, +of} Con{+at, +ats}:
      Sound.cons_sound(S.Of(of), xx => Values.fit(of, [xx]), xs => all_fit(ats,
        S.Named{name, of}, xs),
        xs => all_fit(at <> ats, S.Named{name, of}, xs), Check.first(S.Of(of),
          Check.read(of, [at])),
        Check.read(S.Named{name, of}, ats),
        Sound.first_sound(S.Of(of), xx => Values.fit(of, [xx]),
          xx => Values.fit(of, xx), at, Check.read(of, [at]),
          read_sound(of, [at], proper), _xx => ee => ee),
        read_sound(S.Named{name, of}, ats, proper),
        xx => xs => e1 => e2 => one_more(Defs.as_many(S.Of(of), ats, xs),
          Values.fit(of, [xx]), Values.fit(S.Named{name, of}, xs), e1, e2))
    case S.Strict{+of} Con{+at, +ats}:
      +inner = Bools.right(Declared.is_record(of), Declared.proper(of), proper)
      +got = {Check.first(S.Of(of), Check.read(of, [at])) : Check.Read<S.Of(of)>}
      Sound.cons_sound(S.Of(of), xx => Values.fit(of, [xx]), xs => all_fit(ats,
        S.Strict{of}, xs),
        xs => all_fit(at <> ats, S.Strict{of}, xs),
        Check.strict(S.Of(of), got, Declared.names(of), at),
        Check.read(S.Strict{of}, ats),
        strict_sound(S.Of(of), xx => Values.fit(of, [xx]), got, Declared.names(of), at,
          Sound.first_sound(S.Of(of), xx => Values.fit(of, [xx]),
            xx => Values.fit(of, xx), at, Check.read(of, [at]),
            read_sound(of, [at], inner), _xx => ee => ee)),
        read_sound(S.Strict{of}, ats, proper),
        xx => xs => e1 => e2 => one_more(Defs.as_many(S.Of(of), ats, xs),
          Values.fit(of, [xx]), Values.fit(S.Strict{of}, xs), e1, e2))
    case S.Dict{+of} Con{+at, +ats}:
      +members = {Json.members(Check.value.of(at)) : List<&2, Value.Member()>}
      +got = {Check.read(of, Check.entries(members, Check.way.of(at))) : Check.Read<List<&2, S.Of(of)>>}
      Sound.cons_sound(S.Of(S.Dict{of}), xx => map_fits(of, xx), xs => all_fit(ats, S.Dict{of}, xs),
        xs => all_fit(at <> ats, S.Dict{of}, xs), Check.map(S.Of(of), at, members, got),
        Check.read(S.Dict{of}, ats),
        map_sound(of, at, members, got,
          read_sound(of, Check.entries(members, Check.way.of(at)), proper)),
        read_sound(S.Dict{of}, ats, proper),
        xx => xs => e1 => e2 => one_more(Defs.as_many(S.Of(S.Dict{of}), ats, xs),
          map_fits(of, xx), Values.fit(S.Dict{of}, xs), e1, e2))
    case S.End{} Con{+at, +ats}:
      Sound.cons_sound(Unit, xx => Leaves.any(Unit, xx), xs => all_fit(ats,
        S.End{}, xs),
        xs => all_fit(at <> ats, S.End{}, xs), Check.after(Unit,
          Check.not.record(at), Check.Good{Unit{}}),
        Check.read(S.End{}, ats),
        Sound.after_sound(Unit, xx => Leaves.any(Unit, xx),
          Check.not.record(at), Check.Good{Unit{}}, {==}),
        read_sound(S.End{}, ats, proper),
        _xx => _xs => _e1 => e2 => e2)
    case S.Row{+name, +says, +presence, +of, +rest} Con{+at, +ats}:
      Sound.cons_sound(Sigma<&2, &2, S.Held(presence, S.Of(of)),
        _ => S.Of(rest)>, xx => pair_fits(presence, of, rest, xx),
        xs => all_fit(ats, S.Row{name, says, presence, of, rest}, xs),
        xs => all_fit(at <> ats, S.Row{name, says, presence, of, rest}, xs),
          Check.both(S.Held(presence, S.Of(of)), S.Of(rest),
          Check.after(S.Held(presence, S.Of(of)), Defs.repeated.in(name, at),
            Check.after(S.Held(presence, S.Of(of)),
              Defs.lacking.in(presence, name, at),
              Check.held(presence, S.Of(of),
                Check.read(of, Defs.given.in(S.sent(presence, of), name, at))))),
          Check.first(S.Of(rest), Check.read(rest, [at]))),
        Check.read(S.Row{name, says, presence, of, rest}, ats),
        row_sound(name, presence, of, rest, at,
          Rows.record(name, of, rest, proper),
          Rows.proper(name, of, rest, proper),
          Json.is_obj(Check.value.of(at)), Defs.repeated.in(name, at), {==},
          read_sound(of, Defs.given.in(S.sent(presence, of), name, at),
            Rows.inside(name, of, rest, proper)),
          read_sound(rest, [at], Rows.proper(name, of, rest, proper))),
        read_sound(S.Row{name, says, presence, of, rest}, ats, proper),
        xx => xs => e1 => e2 => pair_more(name, says, presence, of, rest, at,
          ats,
          xx, xs, e1, e2))
