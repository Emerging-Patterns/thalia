# The loops of quick.bend read what its readers do.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../shape.bend as S
import ../check.bend as Check
import ../number.bend as N
import ../declared.bend as Declared
import ../dict.bend as Dict
import ../flat.bend as Flat
import ../quick.bend as Quick
import ./quick.bend as QuickFacts
import ./flat.bend as FlatFacts

# --- what was read so far ---

# what is read after what was read, which is the last first
def join(  # noqa: L001 only proofs read it
  -A: Data,
  done: Maybe<&2, List<&2, A>>,
  got: Maybe<&2, List<&2, A>>
) -> Maybe<&2, List<&2, A>>:
  match done got:
    case Some{before} Some{values}:
      Some{List.reverse.go(&2, A, before, values)}
    case _ _:
      None{}

# after nothing, what is read is what is read
law join_none:
  for -A: Data
  for +got: Maybe<&2, List<&2, A>>
  {join(A, Some{Nil{}}, got) == got : Maybe<&2, List<&2, A>>}

# by what was read
def join_none(A, got):
  match got:
    case Some{_}:
      {==}
    case None{}:
      {==}

# nothing read after what was read finishes it
law join_end:
  for -A: Data
  for +done: Maybe<&2, List<&2, A>>
  {Quick.finished(A, done) == join(A, done, Some{Nil{}}) : Maybe<&2, List<&2, A>>}

# by what was read before
def join_end(A, done):
  match done:
    case Some{_}:
      {==}
    case None{}:
      {==}

# after anything, nothing is nothing
law join_no:
  for -A: Data
  for +done: Maybe<&2, List<&2, A>>
  {None{} == join(A, done, None{}) : Maybe<&2, List<&2, A>>}

# by what was read before
def join_no(A, done):
  match done:
    case Some{_}:
      {==}
    case None{}:
      {==}

# a loop that read the rest after one value read all of them
law via:
  for -A: Data
  for +done: Maybe<&2, List<&2, A>>
  for +looped: Maybe<&2, A>
  for +one: Maybe<&2, A>
  for +more: Maybe<&2, List<&2, A>>
  for +out: Maybe<&2, List<&2, A>>
  for +rest: {out == join(A, Quick.pushed(A, looped, done), more) : Maybe<&2, List<&2, A>>}
  for +same: {looped == one : Maybe<&2, A>}
  {out == join(A, done, Quick.cons(A, one, more)) : Maybe<&2, List<&2, A>>}

# one value pushed is one value put before the rest
law step:
  for -A: Data
  for +done: Maybe<&2, List<&2, A>>
  for +one: Maybe<&2, A>
  for +more: Maybe<&2, List<&2, A>>
  {join(A, Quick.pushed(A, one, done), more) == join(A, done, Quick.cons(A, one, more))
    : Maybe<&2, List<&2, A>>}

# by the cases of all three
def step(A, done, one, more):
  match done one more:
    case Some{_} Some{_} Some{_}:
      {==}
    case Some{_} Some{_} None{}:
      {==}
    case Some{_} None{} Some{_}:
      {==}
    case Some{_} None{} None{}:
      {==}
    case None{} Some{_} Some{_}:
      {==}
    case None{} Some{_} None{}:
      {==}
    case None{} None{} Some{_}:
      {==}
    case None{} None{} None{}:
      {==}

# by `step`
def via(A, done, looped, one, more, out, rest, same):
  Equal.trans(Maybe<&2, List<&2, A>>, out, join(A, Quick.pushed(A, one, done), more),
    join(A, done, Quick.cons(A, one, more)),
    Equal.trans(Maybe<&2, List<&2, A>>, out, join(A, Quick.pushed(A, looped, done), more),
      join(A, Quick.pushed(A, one, done), more), rest,
      Equal.cong(Maybe<&2, A>, Maybe<&2, List<&2, A>>, x => join(A, Quick.pushed(A, x, done), more),
        looped, one, same)),
    step(A, done, one, more))

# --- maps ---

# `Flat.values` is `S.items`
law values_same:
  for -A: Data
  for +members: List<&2, S.Named.value(A)>
  for +done: List<&2, A>
  {Flat.values(A, members, done) == List.reverse.go(&2, A, done, S.items(A, members)) : List<&2, A>}

# by the members
def values_same(A, members, done):
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{_, +value}, +more}:
      values_same(A, more, value <> done)

# `Quick.mapped` is `Quick.map`
law mapped_same:
  for -A: Data
  for +value: Value.Json
  for +members: List<&2, Dict.Member()>
  for +got: Maybe<&2, List<&2, A>>
  {Quick.mapped(A, value, members, got) == Quick.map(A, value, members, got)
    : Maybe<&2, List<&2, S.Named.value(A)>>}

# the names of a map's values, either way
law named_same:
  for -A: Data
  for +members: List<&2, Dict.Member()>
  for +got: Maybe<&2, List<&2, A>>
  {Quick.named(A, Flat.keys(members, Nil{}), got) == Quick.zipped(A, S.keys(Value.Json, members), got)
    : Maybe<&2, List<&2, S.Named.value(A)>>}

# by `FlatFacts.keys_same` and `FlatFacts.zip_same`
def named_same(A, members, got):
  match got:
    case None{}:
      {==}
    case Some{+values}:
      +names = {S.keys(Value.Json, members) : List<&2, String>}
      %Equal.sym(List<&2, String>, Flat.keys(members, Nil{}), names, FlatFacts.keys_same(members, Nil{}))
        : {Some{Flat.zip(A, _, values, Nil{})} == Some{S.zip(A, names, values)}
          : Maybe<&2, List<&2, S.Named.value(A)>>}
      Equal.cong(List<&2, S.Named.value(A)>, Maybe<&2, List<&2, S.Named.value(A)>>, x => Some{x},
        Flat.zip(A, names, values, Nil{}), S.zip(A, names, values), FlatFacts.zip_same(A, names, values, Nil{}))

# by `named_same`
def mapped_same(A, value, members, got):
  Equal.cong(Maybe<&2, List<&2, S.Named.value(A)>>, Maybe<&2, List<&2, S.Named.value(A)>>,
    x => Quick.when(List<&2, S.Named.value(A)>, Bool.and(Json.is_obj(value), Quick.none(Dict.twice(members))), x),
    Quick.named(A, Flat.keys(members, Nil{}), got), Quick.zipped(A, S.keys(Value.Json, members), got),
    named_same(A, members, got))

# --- `read` ---

# and the loop finishes what there was
law none_looped:
  for +shape: S.Shape
  for +done: Maybe<&2, List<&2, S.Of(shape)>>
  {Quick.read.loop(shape, Nil{}, done) == Quick.finished(S.Of(shape), done) : Maybe<&2, List<&2, S.Of(shape)>>}

# by the shape
def none_looped(shape, done):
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
    case S.Obj{}:
      {==}
    case S.Any{}:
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
    case S.End{}:
      {==}
    case S.Row{_, _, _, _, _}:
      {==}

# the loop reads what `read` reads after what was read
law loop_same:
  for +shape: S.Shape
  for +values: List<&2, Value.Json>
  for +done: Maybe<&2, List<&2, S.Of(shape)>>
  {Quick.read.loop(shape, values, done) == join(S.Of(shape), done, Quick.read(shape, values))
    : Maybe<&2, List<&2, S.Of(shape)>>}

# `loop_same` of a list read from nothing
def Looped(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +values: List<&2, Value.Json>
) -> Type:
  {Quick.read.loop(of, values, Some{Nil{}}) == join(S.Of(of), Some{Nil{}}, Quick.read(of, values))
    : Maybe<&2, List<&2, S.Of(of)>>}

# a list that a value holds, read from nothing
def inner(
  +of: S.Shape,
  +values: List<&2, Value.Json>,
  same: Looped(of, values)
) -> {Quick.read.loop(of, values, Some{Nil{}}) == Quick.read(of, values) : Maybe<&2, List<&2, S.Of(of)>>}:
  Equal.trans(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.loop(of, values, Some{Nil{}}),
    join(S.Of(of), Some{Nil{}}, Quick.read(of, values)), Quick.read(of, values), same,
    join_none(S.Of(of), Quick.read(of, values)))

# a record's two parts, by what each was read as
law row_parts:
  for +presence: S.Presence
  for +of: S.Shape
  for +rest: S.Shape
  for +errors: List<&2, Value.Json>
  for +field: Maybe<&2, List<&2, S.Of(of)>>
  for +others: Maybe<&2, List<&2, S.Of(rest)>>
  for +field2: Maybe<&2, List<&2, S.Of(of)>>
  for +others2: Maybe<&2, List<&2, S.Of(rest)>>
  for +field_is: {field == field2 : Maybe<&2, List<&2, S.Of(of)>>}
  for +others_is: {others == others2 : Maybe<&2, List<&2, S.Of(rest)>>}
  {Quick.clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, errors,
      Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), Quick.held(presence, S.Of(of), field),
        Quick.first(S.Of(rest), others)))
    == Quick.clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, errors,
      Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), Quick.held(presence, S.Of(of), field2),
        Quick.first(S.Of(rest), others2)))
    : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}

# by what is the same
def row_parts(presence, of, rest, errors, field, others, field2, others2, field_is, others_is):
  %field_is
    : {Quick.clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, errors,
        Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), Quick.held(presence, S.Of(of), field),
          Quick.first(S.Of(rest), others)))
      == Quick.clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, errors,
        Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), Quick.held(presence, S.Of(of), _),
          Quick.first(S.Of(rest), others2)))
      : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
  %others_is
    : {Quick.clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, errors,
        Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), Quick.held(presence, S.Of(of), field),
          Quick.first(S.Of(rest), others)))
      == Quick.clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, errors,
        Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), Quick.held(presence, S.Of(of), field),
          Quick.first(S.Of(rest), _)))
      : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
  {==}

# by the shape, one case for each as `read` has them
def loop_same(shape, values, done):
  match shape values:
    case +shape Nil{}:
      %Equal.sym(Maybe<&2, List<&2, S.Of(shape)>>, Quick.read(shape, Nil{}), Some{Nil{}}, QuickFacts.none_read(shape))
        : {Quick.read.loop(shape, Nil{}, done) == join(S.Of(shape), done, _) : Maybe<&2, List<&2, S.Of(shape)>>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(shape)>>, Quick.read.loop(shape, Nil{}, done),
          Quick.finished(S.Of(shape), done), none_looped(shape, done))
        : {_ == join(S.Of(shape), done, Some{Nil{}}) : Maybe<&2, List<&2, S.Of(shape)>>}
      join_end(S.Of(shape), done)
    case S.Str{} Con{+value, +more}:
      +looped = {Json.as_str(value) : Maybe<&2, String>}
      via(String, done, looped, Json.as_str(value),
        Quick.read(S.Str{}, more), Quick.read.loop(S.Str{}, more, Quick.pushed(String, looped, done)),
        loop_same(S.Str{}, more, Quick.pushed(String, looped, done)),
        {==})
    case S.One{+names} Con{+value, +more}:
      +looped = {Quick.one(names, Json.as_str(value)) : Maybe<&2, String>}
      via(String, done, looped, Quick.one(names, Json.as_str(value)),
        Quick.read(S.One{names}, more), Quick.read.loop(S.One{names}, more, Quick.pushed(String, looped, done)),
        loop_same(S.One{names}, more, Quick.pushed(String, looped, done)),
        {==})
    case S.Formed{+form} Con{+value, +more}:
      +looped = {Quick.formed(form, Json.as_str(value)) : Maybe<&2, String>}
      via(String, done, looped, Quick.formed(form, Json.as_str(value)),
        Quick.read(S.Formed{form}, more), Quick.read.loop(S.Formed{form}, more, Quick.pushed(String, looped, done)),
        loop_same(S.Formed{form}, more, Quick.pushed(String, looped, done)),
        {==})
    case S.Whole{+low, +high} Con{+value, +more}:
      +looped = {Quick.whole(low, high, Json.as_num(value)) : Maybe<&2, U32>}
      via(U32, done, looped, Quick.whole(low, high, Json.as_num(value)),
        Quick.read(S.Whole{low, high}, more),
          Quick.read.loop(S.Whole{low, high}, more, Quick.pushed(U32, looped, done)),
        loop_same(S.Whole{low, high}, more, Quick.pushed(U32, looped, done)),
        {==})
    case S.Signed{+low, +high} Con{+value, +more}:
      +looped = {Quick.signed(low, high, Json.as_num(value)) : Maybe<&2, N.Int>}
      via(N.Int, done, looped, Quick.signed(low, high, Json.as_num(value)),
        Quick.read(S.Signed{low, high}, more),
          Quick.read.loop(S.Signed{low, high}, more, Quick.pushed(N.Int, looped, done)),
        loop_same(S.Signed{low, high}, more, Quick.pushed(N.Int, looped, done)),
        {==})
    case S.Dec{} Con{+value, +more}:
      +looped = {Quick.decimal(Json.as_num(value)) : Maybe<&2, S.Decimal>}
      via(S.Decimal, done, looped, Quick.decimal(Json.as_num(value)),
        Quick.read(S.Dec{}, more), Quick.read.loop(S.Dec{}, more, Quick.pushed(S.Decimal, looped, done)),
        loop_same(S.Dec{}, more, Quick.pushed(S.Decimal, looped, done)),
        {==})
    case S.Flag{} Con{+value, +more}:
      +looped = {Json.as_bool(value) : Maybe<&2, Bool>}
      via(Bool, done, looped, Json.as_bool(value),
        Quick.read(S.Flag{}, more), Quick.read.loop(S.Flag{}, more, Quick.pushed(Bool, looped, done)),
        loop_same(S.Flag{}, more, Quick.pushed(Bool, looped, done)),
        {==})
    case S.Obj{} Con{+value, +more}:
      +looped = {Quick.when(Value.Json, Json.is_obj(value), Some{value}) : Maybe<&2, Value.Json>}
      via(Value.Json, done, looped, Quick.when(Value.Json, Json.is_obj(value), Some{value}),
        Quick.read(S.Obj{}, more), Quick.read.loop(S.Obj{}, more, Quick.pushed(Value.Json, looped, done)),
        loop_same(S.Obj{}, more, Quick.pushed(Value.Json, looped, done)),
        {==})
    case S.Any{} Con{+value, +more}:
      +looped = {Some{value} : Maybe<&2, Value.Json>}
      via(Value.Json, done, looped, Some{value},
        Quick.read(S.Any{}, more), Quick.read.loop(S.Any{}, more, Quick.pushed(Value.Json, looped, done)),
        loop_same(S.Any{}, more, Quick.pushed(Value.Json, looped, done)),
        {==})
    case S.End{} Con{+value, +more}:
      +looped = {Quick.when(Unit, Json.is_obj(value), Some{Unit{}}) : Maybe<&2, Unit>}
      via(Unit, done, looped, Quick.when(Unit, Json.is_obj(value), Some{Unit{}}),
        Quick.read(S.End{}, more), Quick.read.loop(S.End{}, more, Quick.pushed(Unit, looped, done)),
        loop_same(S.End{}, more, Quick.pushed(Unit, looped, done)),
        {==})
    case S.Many{+of} Con{+value, +more}:
      +looped = {Quick.when(List<&2, S.Of(of)>, Json.is_arr(value),
        Quick.read.loop(of, Json.items(value), Some{Nil{}})) : Maybe<&2, List<&2, S.Of(of)>>}
      via(List<&2, S.Of(of)>, done, looped,
        Quick.when(List<&2, S.Of(of)>, Json.is_arr(value), Quick.read(of, Json.items(value))),
        Quick.read(S.Many{of}, more), Quick.read.loop(S.Many{of}, more,
          Quick.pushed(List<&2, S.Of(of)>, looped, done)),
        loop_same(S.Many{of}, more, Quick.pushed(List<&2, S.Of(of)>, looped, done)),
        Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, List<&2, S.Of(of)>>,
          x => Quick.when(List<&2, S.Of(of)>, Json.is_arr(value), x),
          Quick.read.loop(of, Json.items(value), Some{Nil{}}), Quick.read(of, Json.items(value)),
          inner(of, Json.items(value), loop_same(of, Json.items(value), Some{Nil{}}))))
    case S.Opt{+of} Con{+value, +more}:
      +looped = {Quick.perhaps(S.Of(of), Quick.read.loop(of, Quick.unless.null(value), Some{Nil{}}))
        : Maybe<&2, Maybe<&2, S.Of(of)>>}
      via(Maybe<&2, S.Of(of)>, done, looped, Quick.perhaps(S.Of(of), Quick.read(of, Quick.unless.null(value))),
        Quick.read(S.Opt{of}, more), Quick.read.loop(S.Opt{of}, more,
          Quick.pushed(Maybe<&2, S.Of(of)>, looped, done)),
        loop_same(S.Opt{of}, more, Quick.pushed(Maybe<&2, S.Of(of)>, looped, done)),
        Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, Maybe<&2, S.Of(of)>>, x => Quick.perhaps(S.Of(of), x),
          Quick.read.loop(of, Quick.unless.null(value), Some{Nil{}}), Quick.read(of, Quick.unless.null(value)),
          inner(of, Quick.unless.null(value), loop_same(of, Quick.unless.null(value), Some{Nil{}}))))
    case S.Named{+name, +of} Con{+value, +more}:
      +looped = {Quick.first(S.Of(of), Quick.read.loop(of, [value], Some{Nil{}})) : Maybe<&2, S.Of(of)>}
      via(S.Of(of), done, looped, Quick.first(S.Of(of), Quick.read(of, [value])),
        Quick.read(S.Named{name, of}, more),
          Quick.read.loop(S.Named{name, of}, more, Quick.pushed(S.Of(of), looped, done)),
        loop_same(S.Named{name, of}, more, Quick.pushed(S.Of(of), looped, done)),
        Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, S.Of(of)>, x => Quick.first(S.Of(of), x),
          Quick.read.loop(of, [value], Some{Nil{}}), Quick.read(of, [value]),
          inner(of, [value], loop_same(of, [value], Some{Nil{}}))))
    case S.Strict{+of} Con{+value, +more}:
      +names = {Declared.names(of) : List<&2, String>}
      +looped = {Quick.when(S.Of(of), Flat.known(value, names),
        Quick.first(S.Of(of), Quick.read.loop(of, [value], Some{Nil{}}))) : Maybe<&2, S.Of(of)>}
      +middle = {Quick.when(S.Of(of), Check.known(value, names),
        Quick.first(S.Of(of), Quick.read.loop(of, [value], Some{Nil{}}))) : Maybe<&2, S.Of(of)>}
      +one = {Quick.when(S.Of(of), Check.known(value, names), Quick.first(S.Of(of), Quick.read(of, [value])))
        : Maybe<&2, S.Of(of)>}
      via(S.Of(of), done, looped, one,
        Quick.read(S.Strict{of}, more), Quick.read.loop(S.Strict{of}, more, Quick.pushed(S.Of(of), looped, done)),
        loop_same(S.Strict{of}, more, Quick.pushed(S.Of(of), looped, done)),
        Equal.trans(Maybe<&2, S.Of(of)>, looped, middle, one,
          Equal.cong(Bool, Maybe<&2, S.Of(of)>,
            x => Quick.when(S.Of(of), x, Quick.first(S.Of(of), Quick.read.loop(of, [value], Some{Nil{}}))),
            Flat.known(value, names), Check.known(value, names), FlatFacts.known_same(value, names)),
          Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, S.Of(of)>,
            x => Quick.when(S.Of(of), Check.known(value, names), Quick.first(S.Of(of), x)),
            Quick.read.loop(of, [value], Some{Nil{}}), Quick.read(of, [value]),
            inner(of, [value], loop_same(of, [value], Some{Nil{}})))))
    case S.Dict{+of} Con{+value, +more}:
      +members = {Json.members(value) : List<&2, Dict.Member()>}
      +values = {Flat.values(Value.Json, members, Nil{}) : List<&2, Value.Json>}
      +items = {S.items(Value.Json, members) : List<&2, Value.Json>}
      +got = {Quick.read.loop(of, values, Some{Nil{}}) : Maybe<&2, List<&2, S.Of(of)>>}
      +looped = {Quick.mapped(S.Of(of), value, members, got) : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}
      +middle = {Quick.map(S.Of(of), value, members, got) : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}
      +one = {Quick.map(S.Of(of), value, members, Quick.read(of, items))
        : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}
      via(List<&2, S.Named.value(S.Of(of))>, done, looped, one,
        Quick.read(S.Dict{of}, more),
        Quick.read.loop(S.Dict{of}, more, Quick.pushed(List<&2, S.Named.value(S.Of(of))>, looped, done)),
        loop_same(S.Dict{of}, more, Quick.pushed(List<&2, S.Named.value(S.Of(of))>, looped, done)),
        Equal.trans(Maybe<&2, List<&2, S.Named.value(S.Of(of))>>, looped, middle, one,
          mapped_same(S.Of(of), value, members, got),
          Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, List<&2, S.Named.value(S.Of(of))>>,
            x => Quick.map(S.Of(of), value, members, x), got, Quick.read(of, items),
            %values_same(Value.Json, members, Nil{})
              : {got == Quick.read(of, _) : Maybe<&2, List<&2, S.Of(of)>>}
            inner(of, values, loop_same(of, values, Some{Nil{}})))))
    case S.Row{+name, +says, +presence, +of, +rest} Con{+value, +more}:
      +errors = {Check.repeated(Nil{}, value, name) : List<&2, Value.Json>}
      +given = {Quick.given(S.sent(presence, of), Check.member(value, name)) : List<&2, Value.Json>}
      +row = {S.Row{name, says, presence, of, rest} : S.Shape}
      +field = {Quick.read.loop(of, given, Some{Nil{}}) : Maybe<&2, List<&2, S.Of(of)>>}
      +others = {Quick.read.loop(rest, [value], Some{Nil{}}) : Maybe<&2, List<&2, S.Of(rest)>>}
      +looped = {Quick.clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, errors,
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), Quick.held(presence, S.Of(of), field),
            Quick.first(S.Of(rest), others)))
        : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      +one = {Quick.clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, errors,
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), Quick.held(presence, S.Of(of), Quick.read(of, given)),
            Quick.first(S.Of(rest), Quick.read(rest, [value]))))
        : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      via(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, done, looped, one,
        Quick.read(row, more),
        Quick.read.loop(row, more, Quick.pushed(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, looped,
          done)),
        loop_same(row, more, Quick.pushed(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, looped, done)),
        row_parts(presence, of, rest, errors, field, others, Quick.read(of, given), Quick.read(rest, [value]),
          inner(of, given, loop_same(of, given, Some{Nil{}})),
          inner(rest, [value], loop_same(rest, [value], Some{Nil{}}))))

# --- a record's members in turn ---

# as `rebuilt` puts them back, onto what was found
def restored(  # noqa: L001 only proofs read it
  passed: List<&2, Sigma<&2, &2, String, _ => Value.Json>>,
  found: Quick.Found()
) -> Quick.Found():
  match passed:
    case Nil{}:
      found
    case Con{Tuple{key, val}, more}:
      restored(more, Quick.keep(key, val, found))

# what is put back onto an object's members is put back before them
law restored_object:
  for +passed: List<&2, Sigma<&2, &2, String, _ => Value.Json>>
  for +got: Maybe<&2, Value.Json>
  for +others: Value.Json
  {(got, Value.JObj{Quick.rebuilt(passed, others)}) == restored(passed, (got, Value.JObj{others}))
    : Quick.Found()}

# by the members passed
def restored_object(passed, got, others):
  match passed:
    case Nil{}:
      {==}
    case Con{Tuple{+key, +val}, +more}:
      restored_object(more, got, Value.JPair{key, val, others})

# `Quick.taken.loop` is `Quick.taken` with the members passed put back
law taken_same:
  for +members: Value.Json
  for +name: String
  for +passed: List<&2, Sigma<&2, &2, String, _ => Value.Json>>
  {Quick.taken.loop(members, name, passed) == restored(passed, Quick.taken(members, name)) : Quick.Found()}

# `taken_same` of some members
def Took(  # noqa: L001 only proofs read it
  +members: Value.Json,
  +name: String,
  +passed: List<&2, Sigma<&2, &2, String, _ => Value.Json>>
) -> Type:
  {Quick.taken.loop(members, name, passed) == restored(passed, Quick.taken(members, name)) : Quick.Found()}

# a member, by whether it has the name
def taken.one(
  same: Bool,
  +key: String,
  +val: Value.Json,
  +others: Value.Json,
  +name: String,
  +passed: List<&2, Sigma<&2, &2, String, _ => Value.Json>>,
  next: Took(others, name, (key, val) <> passed)
) -> {Quick.taken.hit(same, val, others, passed, _u => Quick.taken.loop(others, name, (key, val) <> passed))
  == restored(passed, Quick.taken.on(same, val, others, _u => Quick.keep(key, val, Quick.taken(others, name))))
  : Quick.Found()}:
  match same:
    case True{}:
      restored_object(passed, Some{val}, others)
    case False{}:
      next

# by the members
def taken_same(members, name, passed):
  match members:
    case Value.JPair{+key, +val, +others}:
      taken.one(Value.find.eq(key, name), key, val, others, name, passed,
        taken_same(others, name, (key, val) <> passed))
    case Value.JNull{}:
      restored_object(passed, Check.member.in(Value.JNull{}, name), Value.JNull{})
    case Value.JNil{}:
      restored_object(passed, Check.member.in(Value.JNil{}, name), Value.JNil{})
    case Value.JBool{+a}:
      restored_object(passed, Check.member.in(Value.JBool{a}, name), Value.JBool{a})
    case Value.JNum{+a}:
      restored_object(passed, Check.member.in(Value.JNum{a}, name), Value.JNum{a})
    case Value.JStr{+a}:
      restored_object(passed, Check.member.in(Value.JStr{a}, name), Value.JStr{a})
    case Value.JArr{+a}:
      restored_object(passed, Check.member.in(Value.JArr{a}, name), Value.JArr{a})
    case Value.JObj{+a}:
      restored_object(passed, Check.member.in(Value.JObj{a}, name), Value.JObj{a})
    case Value.JCons{+a, +b}:
      restored_object(passed, Check.member.in(Value.JCons{a, b}, name), Value.JCons{a, b})
    case Value.JSpan{+a, +b}:
      restored_object(passed, Check.member.in(Value.JSpan{a, b}, name), Value.JSpan{a, b})
    case Value.JBind{+a, +b, +c, +d}:
      restored_object(passed, Check.member.in(Value.JBind{a, b, c, d}, name), Value.JBind{a, b, c, d})

# `Quick.turn.loop` is `Quick.turn`
law turn_same:
  for +value: Value.Json
  for +name: String
  {Quick.turn.loop(value, name) == Quick.turn(value, name) : Quick.Found()}

# the first member, by whether it has the name
def turn.one(
  same: Bool,
  +key: String,
  +val: Value.Json,
  +others: Value.Json,
  +name: String
) -> {Quick.turn.loop.on(same, key, val, others, name) == Quick.turn.on(same, key, val, others, name)
  : Quick.Found()}:
  match same:
    case True{}:
      {==}
    case False{}:
      taken_same(others, name, [(key, val)])

# by the value
def turn_same(value, name):
  match value:
    case Value.JObj{Value.JPair{+key, +val, +others}}:
      turn.one(Value.find.eq(key, name), key, val, others, name)
    case Value.JObj{Value.JNull{}}:
      taken_same(Value.JNull{}, name, Nil{})
    case Value.JObj{Value.JNil{}}:
      taken_same(Value.JNil{}, name, Nil{})
    case Value.JObj{Value.JBool{+a}}:
      taken_same(Value.JBool{a}, name, Nil{})
    case Value.JObj{Value.JNum{+a}}:
      taken_same(Value.JNum{a}, name, Nil{})
    case Value.JObj{Value.JStr{+a}}:
      taken_same(Value.JStr{a}, name, Nil{})
    case Value.JObj{Value.JArr{+a}}:
      taken_same(Value.JArr{a}, name, Nil{})
    case Value.JObj{Value.JObj{+a}}:
      taken_same(Value.JObj{a}, name, Nil{})
    case Value.JObj{Value.JCons{+a, +b}}:
      taken_same(Value.JCons{a, b}, name, Nil{})
    case Value.JObj{Value.JSpan{+a, +b}}:
      taken_same(Value.JSpan{a, b}, name, Nil{})
    case Value.JObj{Value.JBind{+a, +b, +c, +d}}:
      taken_same(Value.JBind{a, b, c, d}, name, Nil{})
    case Value.JNull{}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}

# `Quick.untouched.loop` is `Quick.untouched`, once what is before them is so
law untouched_same:
  for +members: Value.Json
  for +names: List<&2, String>
  for +so: Bool
  {Quick.untouched.loop(members, names, so) == Bool.and(so, Quick.untouched(members, names)) : Bool}

# by the members
def untouched_same(members, names, so):
  match members so:
    case Value.JPair{+key, _, +more} True{}:
      untouched_same(more, names, Bool.not(Declared.has(key, names)))
    case Value.JNull{} False{}:
      {==}
    case Value.JNull{} True{}:
      {==}
    case Value.JNil{} False{}:
      {==}
    case Value.JNil{} True{}:
      {==}
    case Value.JBool{_} False{}:
      {==}
    case Value.JBool{_} True{}:
      {==}
    case Value.JNum{_} False{}:
      {==}
    case Value.JNum{_} True{}:
      {==}
    case Value.JStr{_} False{}:
      {==}
    case Value.JStr{_} True{}:
      {==}
    case Value.JArr{_} False{}:
      {==}
    case Value.JArr{_} True{}:
      {==}
    case Value.JObj{_} False{}:
      {==}
    case Value.JObj{_} True{}:
      {==}
    case Value.JCons{_, _} False{}:
      {==}
    case Value.JCons{_, _} True{}:
      {==}
    case Value.JSpan{_, _} False{}:
      {==}
    case Value.JSpan{_, _} True{}:
      {==}
    case Value.JBind{_, _, _, _} False{}:
      {==}
    case Value.JBind{_, _, _, _} True{}:
      {==}
    case Value.JPair{_, _, _} False{}:
      {==}

# `Quick.spent.loop` is `Quick.spent`
law spent_same:
  for +value: Value.Json
  for +record: S.Shape
  {Quick.spent.loop(value, record) == Quick.spent(value, record) : Bool}

# by the value
def spent_same(value, record):
  match value:
    case Value.JObj{Value.JNil{}}:
      {==}
    case Value.JObj{Value.JPair{+key, +val, +others}}:
      untouched_same(Value.JPair{key, val, others}, Declared.names(record), True{})
    case Value.JObj{Value.JNull{}}:
      untouched_same(Value.JNull{}, Declared.names(record), True{})
    case Value.JObj{Value.JBool{+a}}:
      untouched_same(Value.JBool{a}, Declared.names(record), True{})
    case Value.JObj{Value.JNum{+a}}:
      untouched_same(Value.JNum{a}, Declared.names(record), True{})
    case Value.JObj{Value.JStr{+a}}:
      untouched_same(Value.JStr{a}, Declared.names(record), True{})
    case Value.JObj{Value.JArr{+a}}:
      untouched_same(Value.JArr{a}, Declared.names(record), True{})
    case Value.JObj{Value.JObj{+a}}:
      untouched_same(Value.JObj{a}, Declared.names(record), True{})
    case Value.JObj{Value.JCons{+a, +b}}:
      untouched_same(Value.JCons{a, b}, Declared.names(record), True{})
    case Value.JObj{Value.JSpan{+a, +b}}:
      untouched_same(Value.JSpan{a, b}, Declared.names(record), True{})
    case Value.JObj{Value.JBind{+a, +b, +c, +d}}:
      untouched_same(Value.JBind{a, b, c, d}, Declared.names(record), True{})
    case Value.JNull{}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}

# the loop of turns reads what `read.turns` reads after what was read
law turns_same:
  for +shape: S.Shape
  for +values: List<&2, Value.Json>
  for +record: S.Shape
  for +done: Maybe<&2, List<&2, S.Of(shape)>>
  {Quick.turns.loop(shape, values, record, done) == join(S.Of(shape), done, Quick.read.turns(shape, values, record))
    : Maybe<&2, List<&2, S.Of(shape)>>}

# `turns_same` of a list read from nothing
def Turned(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +values: List<&2, Value.Json>,
  +record: S.Shape
) -> Type:
  {Quick.turns.loop(of, values, record, Some{Nil{}})
    == join(S.Of(of), Some{Nil{}}, Quick.read.turns(of, values, record)) : Maybe<&2, List<&2, S.Of(of)>>}

# a list that a value holds, read in turns from nothing
def inner.turns(
  +of: S.Shape,
  +values: List<&2, Value.Json>,
  +record: S.Shape,
  same: Turned(of, values, record)
) -> {Quick.turns.loop(of, values, record, Some{Nil{}}) == Quick.read.turns(of, values, record)
  : Maybe<&2, List<&2, S.Of(of)>>}:
  Equal.trans(Maybe<&2, List<&2, S.Of(of)>>, Quick.turns.loop(of, values, record, Some{Nil{}}),
    join(S.Of(of), Some{Nil{}}, Quick.read.turns(of, values, record)), Quick.read.turns(of, values, record), same,
    join_none(S.Of(of), Quick.read.turns(of, values, record)))

# nothing is read in turns of no values
law none_turned:
  for +shape: S.Shape
  for +record: S.Shape
  for +done: Maybe<&2, List<&2, S.Of(shape)>>
  {Quick.turns.loop(shape, Nil{}, record, done) == join(S.Of(shape), done, Quick.read.turns(shape, Nil{}, record))
    : Maybe<&2, List<&2, S.Of(shape)>>}

# by the shape
def none_turned(shape, record, done):
  match shape:
    case S.Str{}:
      join_end(S.Of(S.Str{}), done)
    case S.One{a}:
      join_end(S.Of(S.One{a}), done)
    case S.Formed{a}:
      join_end(S.Of(S.Formed{a}), done)
    case S.Whole{a, b}:
      join_end(S.Of(S.Whole{a, b}), done)
    case S.Signed{a, b}:
      join_end(S.Of(S.Signed{a, b}), done)
    case S.Dec{}:
      join_end(S.Of(S.Dec{}), done)
    case S.Flag{}:
      join_end(S.Of(S.Flag{}), done)
    case S.Obj{}:
      join_end(S.Of(S.Obj{}), done)
    case S.Any{}:
      join_end(S.Of(S.Any{}), done)
    case S.Many{a}:
      join_end(S.Of(S.Many{a}), done)
    case S.Opt{a}:
      join_end(S.Of(S.Opt{a}), done)
    case S.Named{a, b}:
      join_end(S.Of(S.Named{a, b}), done)
    case S.Strict{a}:
      join_end(S.Of(S.Strict{a}), done)
    case S.Dict{a}:
      join_end(S.Of(S.Dict{a}), done)
    case S.End{}:
      join_end(S.Of(S.End{}), done)
    case S.Row{a, b, c, d, e}:
      join_end(S.Of(S.Row{a, b, c, d, e}), done)

# the field of a record read in turns, whatever it was given
def FieldTurned(  # noqa: L001 only proofs read it
  +of: S.Shape
) -> Type:
  @+given: List<&2, Value.Json> ->
    {Quick.turns.loop(of, given, of, Some{Nil{}}) == Quick.read.turns(of, given, of) : Maybe<&2, List<&2, S.Of(of)>>}

# the rest of a record read in turns, whatever is left
def OthersTurned(  # noqa: L001 only proofs read it
  +rest: S.Shape,
  +record: S.Shape
) -> Type:
  @+left: Value.Json ->
    {Quick.turns.loop(rest, [left], record, Some{Nil{}}) == Quick.read.turns(rest, [left], record)
      : Maybe<&2, List<&2, S.Of(rest)>>}

# a record's field, once it is taken out
def turns.row(
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  found: Quick.Found(),
  field_is: FieldTurned(of),
  others_is: OthersTurned(rest, record)
) -> {Quick.apart(Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>, found,
      got => left => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
        Quick.held(presence, S.Of(of), Quick.turns.loop(of, Quick.given(S.sent(presence, of), got), of, Some{Nil{}})),
        Quick.first(S.Of(rest), Quick.turns.loop(rest, [left], record, Some{Nil{}}))))
    == Quick.apart(Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>, found,
      got => left => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
        Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), got), of)),
        Quick.first(S.Of(rest), Quick.read.turns(rest, [left], record))))
    : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}:
  match found:
    case Tuple{+got, +left}:
      +given = {Quick.given(S.sent(presence, of), got) : List<&2, Value.Json>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.turns.loop(of, given, of, Some{Nil{}}),
          Quick.read.turns(of, given, of), field_is(given))
        : {Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), Quick.held(presence, S.Of(of), _),
            Quick.first(S.Of(rest), Quick.turns.loop(rest, [left], record, Some{Nil{}})))
          == Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of), Quick.read.turns(of, given, of)),
            Quick.first(S.Of(rest), Quick.read.turns(rest, [left], record)))
          : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(rest)>>, Quick.turns.loop(rest, [left], record, Some{Nil{}}),
          Quick.read.turns(rest, [left], record), others_is(left))
        : {Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of), Quick.read.turns(of, given, of)), Quick.first(S.Of(rest), _))
          == Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of), Quick.read.turns(of, given, of)),
            Quick.first(S.Of(rest), Quick.read.turns(rest, [left], record)))
          : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      {==}

# by the shape, one case for each as `read.turns` has them
def turns_same(shape, values, record, done):
  match shape values:
    case +shape Nil{}:
      none_turned(shape, record, done)
    case S.Many{+of} Con{Value.JArr{+cells}, +more}:
      +inner_values = {Json.items(Value.JArr{cells}) : List<&2, Value.Json>}
      +looped = {Quick.turns.loop(of, inner_values, of, Some{Nil{}}) : Maybe<&2, List<&2, S.Of(of)>>}
      via(List<&2, S.Of(of)>, done, looped, Quick.read.turns(of, inner_values, of),
        Quick.read.turns(S.Many{of}, more, record),
        Quick.turns.loop(S.Many{of}, more, record, Quick.pushed(List<&2, S.Of(of)>, looped, done)),
        turns_same(S.Many{of}, more, record, Quick.pushed(List<&2, S.Of(of)>, looped, done)),
        inner.turns(of, inner_values, of, turns_same(of, inner_values, of, Some{Nil{}})))
    case S.Many{+of} Con{Value.JNull{}, _}:
      join_no(List<&2, S.Of(of)>, done)
    case S.Many{+of} Con{Value.JNil{}, _}:
      join_no(List<&2, S.Of(of)>, done)
    case S.Many{+of} Con{Value.JBool{_}, _}:
      join_no(List<&2, S.Of(of)>, done)
    case S.Many{+of} Con{Value.JNum{_}, _}:
      join_no(List<&2, S.Of(of)>, done)
    case S.Many{+of} Con{Value.JStr{_}, _}:
      join_no(List<&2, S.Of(of)>, done)
    case S.Many{+of} Con{Value.JObj{_}, _}:
      join_no(List<&2, S.Of(of)>, done)
    case S.Many{+of} Con{Value.JCons{_, _}, _}:
      join_no(List<&2, S.Of(of)>, done)
    case S.Many{+of} Con{Value.JSpan{_, _}, _}:
      join_no(List<&2, S.Of(of)>, done)
    case S.Many{+of} Con{Value.JBind{_, _, _, _}, _}:
      join_no(List<&2, S.Of(of)>, done)
    case S.Many{+of} Con{Value.JPair{_, _, _}, _}:
      join_no(List<&2, S.Of(of)>, done)
    case S.Opt{+of} Con{+value, +more}:
      +given = {Quick.unless.null(value) : List<&2, Value.Json>}
      +looped = {Quick.perhaps(S.Of(of), Quick.turns.loop(of, given, of, Some{Nil{}}))
        : Maybe<&2, Maybe<&2, S.Of(of)>>}
      via(Maybe<&2, S.Of(of)>, done, looped, Quick.perhaps(S.Of(of), Quick.read.turns(of, given, of)),
        Quick.read.turns(S.Opt{of}, more, record),
        Quick.turns.loop(S.Opt{of}, more, record, Quick.pushed(Maybe<&2, S.Of(of)>, looped, done)),
        turns_same(S.Opt{of}, more, record, Quick.pushed(Maybe<&2, S.Of(of)>, looped, done)),
        Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, Maybe<&2, S.Of(of)>>, x => Quick.perhaps(S.Of(of), x),
          Quick.turns.loop(of, given, of, Some{Nil{}}), Quick.read.turns(of, given, of),
          inner.turns(of, given, of, turns_same(of, given, of, Some{Nil{}}))))
    case S.Named{+name, +of} Con{+value, +more}:
      +given = {[value] : List<&2, Value.Json>}
      +looped = {Quick.first(S.Of(of), Quick.turns.loop(of, given, of, Some{Nil{}})) : Maybe<&2, S.Of(of)>}
      via(S.Of(of), done, looped, Quick.first(S.Of(of), Quick.read.turns(of, given, of)),
        Quick.read.turns(S.Named{name, of}, more, record),
        Quick.turns.loop(S.Named{name, of}, more, record, Quick.pushed(S.Of(of), looped, done)),
        turns_same(S.Named{name, of}, more, record, Quick.pushed(S.Of(of), looped, done)),
        Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, S.Of(of)>, x => Quick.first(S.Of(of), x),
          Quick.turns.loop(of, given, of, Some{Nil{}}), Quick.read.turns(of, given, of),
          inner.turns(of, given, of, turns_same(of, given, of, Some{Nil{}}))))
    case S.Row{+name, +says, +presence, +of, +rest} Con{+value, +more}:
      +row = {S.Row{name, says, presence, of, rest} : S.Shape}
      +found = {Quick.turn(value, name) : Quick.Found()}
      +looped = {Quick.apart(Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>,
        Quick.turn.loop(value, name),
          got => left => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of), Quick.turns.loop(of, Quick.given(S.sent(presence, of), got), of,
              Some{Nil{}})),
            Quick.first(S.Of(rest), Quick.turns.loop(rest, [left], record, Some{Nil{}}))))
        : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      +middle = {Quick.apart(Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>, found,
          got => left => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of), Quick.turns.loop(of, Quick.given(S.sent(presence, of), got), of,
              Some{Nil{}})),
            Quick.first(S.Of(rest), Quick.turns.loop(rest, [left], record, Some{Nil{}}))))
        : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      +one = {Quick.apart(Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>, found,
          got => left => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of), Quick.read.turns(of, Quick.given(S.sent(presence, of), got), of)),
            Quick.first(S.Of(rest), Quick.read.turns(rest, [left], record))))
        : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      via(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, done, looped, one,
        Quick.read.turns(row, more, record),
        Quick.turns.loop(row, more, record,
          Quick.pushed(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, looped, done)),
        turns_same(row, more, record, Quick.pushed(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          looped, done)),
        Equal.trans(Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>, looped, middle, one,
          Equal.cong(Quick.Found(), Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>,
            x => Quick.apart(Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>, x,
              got => left => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
                Quick.held(presence, S.Of(of), Quick.turns.loop(of, Quick.given(S.sent(presence, of), got), of,
                  Some{Nil{}})),
                Quick.first(S.Of(rest), Quick.turns.loop(rest, [left], record, Some{Nil{}})))),
            Quick.turn.loop(value, name), found, turn_same(value, name)),
          turns.row(presence, of, rest, record, found,
            given => inner.turns(of, given, of, turns_same(of, given, of, Some{Nil{}})),
            left => inner.turns(rest, [left], record, turns_same(rest, [left], record, Some{Nil{}})))))
    case S.End{} Con{+value, +more}:
      +looped = {Quick.when(Unit, Quick.spent.loop(value, record), Some{Unit{}}) : Maybe<&2, Unit>}
      via(Unit, done, looped, Quick.when(Unit, Quick.spent(value, record), Some{Unit{}}),
        Quick.read.turns(S.End{}, more, record),
        Quick.turns.loop(S.End{}, more, record, Quick.pushed(Unit, looped, done)),
        turns_same(S.End{}, more, record, Quick.pushed(Unit, looped, done)),
        Equal.cong(Bool, Maybe<&2, Unit>, x => Quick.when(Unit, x, Some{Unit{}}),
          Quick.spent.loop(value, record), Quick.spent(value, record), spent_same(value, record)))
    case S.Str{} Con{+value, +more}:
      loop_same(S.Str{}, value <> more, done)
    case S.One{+names} Con{+value, +more}:
      loop_same(S.One{names}, value <> more, done)
    case S.Formed{+form} Con{+value, +more}:
      loop_same(S.Formed{form}, value <> more, done)
    case S.Whole{+low, +high} Con{+value, +more}:
      loop_same(S.Whole{low, high}, value <> more, done)
    case S.Signed{+low, +high} Con{+value, +more}:
      loop_same(S.Signed{low, high}, value <> more, done)
    case S.Dec{} Con{+value, +more}:
      loop_same(S.Dec{}, value <> more, done)
    case S.Flag{} Con{+value, +more}:
      loop_same(S.Flag{}, value <> more, done)
    case S.Obj{} Con{+value, +more}:
      loop_same(S.Obj{}, value <> more, done)
    case S.Any{} Con{+value, +more}:
      loop_same(S.Any{}, value <> more, done)
    case S.Strict{+of} Con{+value, +more}:
      loop_same(S.Strict{of}, value <> more, done)
    case S.Dict{+of} Con{+value, +more}:
      loop_same(S.Dict{of}, value <> more, done)

# `Quick.by.loop` is `Quick.read.by`
law by_same:
  for +proper: Bool
  for +shape: S.Shape
  for +values: List<&2, Value.Json>
  {Quick.by.loop(proper, shape, values) == Quick.read.by(proper, shape, values) : Maybe<&2, List<&2, S.Of(shape)>>}

# by `turns_same` and `loop_same`
def by_same(proper, shape, values):
  match proper:
    case True{}:
      inner.turns(shape, values, shape, turns_same(shape, values, shape, Some{Nil{}}))
    case False{}:
      inner(shape, values, loop_same(shape, values, Some{Nil{}}))

# a value that was read quickly is put before the rest
law items.some:
  for +of: S.Shape
  for +got: S.Of(of)
  for +done: Check.Read<List<&2, S.Of(of)>>
  for +more: Check.Read<List<&2, S.Of(of)>>
  for +out: Check.Read<List<&2, S.Of(of)>>
  for +next: {out == FlatFacts.join(S.Of(of), Flat.pushed(S.Of(of), Check.Good{got}, done), more)
    : Check.Read<List<&2, S.Of(of)>>}
  {out == FlatFacts.join(S.Of(of), done, Check.cons(S.Of(of), Check.Good{got}, more))
    : Check.Read<List<&2, S.Of(of)>>}

# by `FlatFacts.step`
def items.some(of, got, done, more, out, next):
  FlatFacts.via(S.Of(of), done, Check.Good{got}, Check.Good{got}, more, out, next, {==})

# --- a list, one value at a time ---

# `Quick.items.loop` is `Quick.items` after what was read
law items_loop:
  for +of: S.Shape
  for +proper: Bool
  for +values: List<&2, Value.Json>
  for +way: List<&2, Value.Json>
  for +n: U32
  for +try: Bool
  for +done: Check.Read<List<&2, S.Of(of)>>
  {Quick.items.loop(of, proper, values, way, n, try, done)
    == FlatFacts.join(S.Of(of), done, Quick.items(of, proper, values, way, n, try))
    : Check.Read<List<&2, S.Of(of)>>}

# the values after one, however they are tried and whatever was read before
def Rest(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +proper: Bool,
  +more: List<&2, Value.Json>,
  +way: List<&2, Value.Json>,
  +n: U32
) -> Type:
  @+again: Bool -> @+after: Check.Read<List<&2, S.Of(of)>> ->
    {Quick.items.loop(of, proper, more, way, U32.add(n, 1), again, after)
      == FlatFacts.join(S.Of(of), after, Quick.items(of, proper, more, way, U32.add(n, 1), again))
      : Check.Read<List<&2, S.Of(of)>>}

# a value, by whether it was read quickly
def items.by(
  +of: S.Shape,
  +proper: Bool,
  +more: List<&2, Value.Json>,
  +way: List<&2, Value.Json>,
  +n: U32,
  +value: Value.Json,
  +done: Check.Read<List<&2, S.Of(of)>>,
  got: Maybe<&2, S.Of(of)>,
  next: Rest(of, proper, more, way, n)
) -> {Quick.items.loop(of, proper, more, way, U32.add(n, 1),
  Quick.item.next(S.Of(of), got, Quick.item.one(of, got, value, way, n)),
      Flat.pushed(S.Of(of), Quick.item.one(of, got, value, way, n), done))
    == FlatFacts.join(S.Of(of), done, Quick.item(of, got, value, way, n,
      again => Quick.items(of, proper, more, way, U32.add(n, 1), again)))
    : Check.Read<List<&2, S.Of(of)>>}:
  match got:
    case Some{+read}:
      +after = {Flat.pushed(S.Of(of), Check.Good{read}, done) : Check.Read<List<&2, S.Of(of)>>}
      items.some(of, read, done, Quick.items(of, proper, more, way, U32.add(n, 1), True{}),
        Quick.items.loop(of, proper, more, way, U32.add(n, 1), True{}, after), next(True{}, after))
    case None{}:
      +at = {[Check.At{Json.num(N.digits(n)) <> way, value}] : List<&2, Check.At>}
      +looped = {Check.first(S.Of(of), Flat.read(of, at)) : Check.Read<S.Of(of)>}
      +one = {Check.first(S.Of(of), Check.read(of, at)) : Check.Read<S.Of(of)>}
      +same = {Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<S.Of(of)>, x => Check.first(S.Of(of), x),
          Flat.read(of, at), Check.read(of, at), FlatFacts.read_same(of, at)) : {looped == one
            : Check.Read<S.Of(of)>}}
      %Equal.sym(Check.Read<S.Of(of)>, looped, one, same)
        : {Quick.items.loop(of, proper, more, way, U32.add(n, 1), Quick.good(S.Of(of), _),
              Flat.pushed(S.Of(of), _, done))
          == FlatFacts.join(S.Of(of), done, Check.cons(S.Of(of), one,
              Quick.items(of, proper, more, way, U32.add(n, 1), Quick.good(S.Of(of), one))))
          : Check.Read<List<&2, S.Of(of)>>}
      +on = {Quick.good(S.Of(of), one) : Bool}
      +put = {Flat.pushed(S.Of(of), one, done) : Check.Read<List<&2, S.Of(of)>>}
      FlatFacts.via(S.Of(of), done, one, one, Quick.items(of, proper, more, way, U32.add(n, 1), on),
        Quick.items.loop(of, proper, more, way, U32.add(n, 1), on, put), next(on, put), {==})

# `Quick.items.loop` reads each value as `Quick.items` does
def items_loop(of, proper, values, way, n, try, done):
  match values:
    case Nil{}:
      FlatFacts.join_end(S.Of(of), done)
    case Con{+value, +more}:
      +got = {Quick.quickly(try, of, proper, value) : Maybe<&2, S.Of(of)>}
      items.by(of, proper, more, way, n, value, done, got,
        again => after => items_loop(of, proper, more, way, U32.add(n, 1), again, after))
