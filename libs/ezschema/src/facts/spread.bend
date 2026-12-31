# A map's field is read a member at a time (quick.bend, `keyed`): what that
# reads is what `read` reads of the map.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../check.bend as Check
import ../number.bend as N
import ../quick.bend as Quick
import ../dict.bend as Dict
import ../shape.bend as S
import ../declared.bend as Declared
import ./bools.bend as Bools
import ./quick.bend as QuickFacts
import ./turns.bend as Turns
import ./quickflat.bend as Loops

# --- a list is read a value at a time ---

# a value before others is what it is when read alone, before them
law split:
  for -A: Data
  for +got: Maybe<&2, A>
  for +more: Maybe<&2, List<&2, A>>
  {Quick.cons(A, got, more) == Quick.cons(A, Quick.first(A, Quick.cons(A, got, Some{Nil{}})), more)
    : Maybe<&2, List<&2, A>>}

# by whether it was read
def split(A, got, more):
  match got:
    case None{}:
      {==}
    case Some{_}:
      {==}

# each value is read by itself
law elementwise:
  for +of: S.Shape
  for +value: Value.Json
  for +more: List<&2, Value.Json>
  {Quick.read(of, value <> more)
    == Quick.cons(S.Of(of), Quick.first(S.Of(of), Quick.read(of, [value])), Quick.read(of, more))
    : Maybe<&2, List<&2, S.Of(of)>>}

# by the shape
def elementwise(of, value, more):
  match of:
    case S.Str{}:
      split(String,
        Json.as_str(value),
        Quick.read(S.Str{}, more))
    case S.One{+names}:
      split(String,
        Quick.one(names, Json.as_str(value)),
        Quick.read(S.One{names}, more))
    case S.Formed{+form}:
      split(String,
        Quick.formed(form, Json.as_str(value)),
        Quick.read(S.Formed{form}, more))
    case S.Whole{+low, +high}:
      split(U32,
        Quick.whole(low, high, Json.as_num(value)),
        Quick.read(S.Whole{low, high}, more))
    case S.Signed{+low, +high}:
      split(N.Int,
        Quick.signed(low, high, Json.as_num(value)),
        Quick.read(S.Signed{low, high}, more))
    case S.Dec{}:
      split(S.Decimal,
        Quick.decimal(Json.as_num(value)),
        Quick.read(S.Dec{}, more))
    case S.Flag{}:
      split(Bool,
        Json.as_bool(value),
        Quick.read(S.Flag{}, more))
    case S.Dict{+of}:
      split(List<&2, S.Named.value(S.Of(of))>,
        Quick.map(S.Of(of), value, Json.members(value),
          Quick.read(of, S.items(Value.Json, Json.members(value)))),
        Quick.read(S.Dict{of}, more))
    case S.Obj{}:
      split(Value.Json,
        Quick.when(Value.Json, Json.is_obj(value), Some{value}),
        Quick.read(S.Obj{}, more))
    case S.Any{}:
      split(Value.Json,
        Some{value},
        Quick.read(S.Any{}, more))
    case S.Many{+of}:
      split(List<&2, S.Of(of)>,
        Quick.when(List<&2, S.Of(of)>, Json.is_arr(value), Quick.read(of, Json.items(value))),
        Quick.read(S.Many{of}, more))
    case S.Opt{+of}:
      split(Maybe<&2, S.Of(of)>,
        Quick.perhaps(S.Of(of), Quick.read(of, Quick.unless.null(value))),
        Quick.read(S.Opt{of}, more))
    case S.Named{+name, +of}:
      split(S.Of(of),
        Quick.first(S.Of(of), Quick.read(of, [value])),
        Quick.read(S.Named{name, of}, more))
    case S.Strict{+of}:
      split(S.Of(of),
        Quick.when(S.Of(of), Check.known(value, Declared.names(of)), Quick.first(S.Of(of), Quick.read(of, [value]))),
        Quick.read(S.Strict{of}, more))
    case S.End{}:
      split(Unit,
        Quick.when(Unit, Json.is_obj(value), Some{Unit{}}),
        Quick.read(S.End{}, more))
    case S.Row{+name, +says, +presence, +of, +rest}:
      split(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Quick.clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          Check.repeated(Nil{}, value, name),
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of),
              Quick.read(of, Quick.given(S.sent(presence, of), Check.member(value, name)))),
            Quick.first(S.Of(rest), Quick.read(rest, [value])))),
        Quick.read(S.Row{name, says, presence, of, rest}, more))

# a member that wasn't read adds nothing
law nothing_added:
  for -A: Data
  for +name: String
  for +got: Maybe<&2, A>
  {Quick.added(A, name, got, None{}) == None{} : Maybe<&2, List<&2, S.Named.value(A)>>}

# by whether it was read
def nothing_added(A, name, got):
  match got:
    case None{}:
      {==}
    case Some{_}:
      {==}

# what two readings agree on, the other one says
def agreed(
  -A: Data,
  turned: Maybe<&2, A>,
  +read: Maybe<&2, A>,
  +value: A,
  agree: Turns.Agrees(A, turned, read),
  +was: {turned == Some{value} : Maybe<&2, A>}
) -> {read == Some{value} : Maybe<&2, A>}:
  match turned:
    case Some{+got}:
      Equal.trans(Maybe<&2, A>, read, Some{got}, Some{value}, agree, was)
    case None{}:
      Empty.absurd({read == Some{value} : Maybe<&2, A>},
        Bools.impossible(Equal.cong(Maybe<&2, A>, Bool, x => Maybe.is_some(&2, A, x), None{}, Some{value}, was)))

# --- the members of a map ---

# nothing stays nothing
law none_stays:
  for +of: S.Shape
  for +proper: Bool
  for +members: List<&2, Dict.Member()>
  {Quick.each(of, proper, members, None{}) == None{}
    : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}

# by the members
def none_stays(of, proper, members):
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{+name, +value}, +more}:
      +got = {Quick.first(S.Of(of), Quick.by.loop(proper, of, [value])) : Maybe<&2, S.Of(of)>}
      %Equal.sym(Maybe<&2, List<&2, S.Named.value(S.Of(of))>>,
          Quick.added(S.Of(of), name, got, None{}), None{}, nothing_added(S.Of(of), name, got))
        : {Quick.each(of, proper, more, _) == None{} : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}
      none_stays(of, proper, more)

# what was read is after those before, which are the last first
def after(  # noqa: L001 only proofs read it
  -A: Data,
  before: List<&2, A>,
  got: Maybe<&2, List<&2, A>>
) -> Maybe<&2, List<&2, A>>:
  match got:
    case None{}:
      None{}
    case Some{values}:
      Some{List.reverse.go(&2, A, before, values)}

# what `each` read of these members after those before, `read` reads
def Each(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +members: List<&2, Dict.Member()>,
  +before: List<&2, S.Named.value(S.Of(of))>,
  +out: List<&2, S.Named.value(S.Of(of))>
) -> Type:
  {after(S.Named.value(S.Of(of)), before, Quick.zipped(S.Of(of), S.keys(Value.Json, members),
      Quick.read(of, S.items(Value.Json, members))))
    == Some{out} : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}

# a member of a map of this shape
def Member.of(of: S.Shape) -> Data:
  S.Named.value(S.Of(of))

# that `each`, going on from here over these members, reads this in the end
def Ran(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +more: List<&2, Dict.Member()>,
  done: Maybe<&2, List<&2, S.Named.value(S.Of(of))>>,
  out: List<&2, S.Named.value(S.Of(of))>
) -> Data:
  {Quick.turned(S.Named.value(S.Of(of)), Quick.each(of, Declared.proper(of), more, done)) == Some{out}
    : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}

# that this was read, and is what came out in the end
def Is(  # noqa: L001 only proofs read it
  +of: S.Shape,
  got: Maybe<&2, List<&2, S.Named.value(S.Of(of))>>,
  out: List<&2, S.Named.value(S.Of(of))>
) -> Data:
  {got == Some{out} : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}

# the values after one that was read
def read.rest(
  +of: S.Shape,
  +name: String,
  +one: S.Of(of),
  +names: List<&2, String>,
  got: Maybe<&2, List<&2, S.Of(of)>>,
  +before: List<&2, S.Named.value(S.Of(of))>,
  +out: List<&2, S.Named.value(S.Of(of))>,
  +rest_read: Is(of, after(Member.of(of), (name, one) <> before, Quick.zipped(S.Of(of), names, got)), out)
) -> {after(S.Named.value(S.Of(of)), before,
      Quick.zipped(S.Of(of), name <> names, Quick.cons(S.Of(of), Some{one}, got)))
    == Some{out} : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}:
  match got:
    case None{}:
      rest_read
    case Some{_}:
      rest_read

# the values were read, when what was turned is them
law read.one:
  for +of: S.Shape
  for +value: Value.Json
  for +one: S.Of(of)
  for +got: {Quick.first(S.Of(of), Quick.by.loop(Declared.proper(of), of, [value])) == Some{one}
    : Maybe<&2, S.Of(of)>}
  {Quick.read(of, [value]) == Some{[one]} : Maybe<&2, List<&2, S.Of(of)>>}

# as `read.by` agrees with `read`
def read.one(of, value, one, got):
  +by = {Quick.read.by(Declared.proper(of), of, [value]) : Maybe<&2, List<&2, S.Of(of)>>}
  +turned = {Equal.trans(Maybe<&2, S.Of(of)>, Quick.first(S.Of(of), by),
      Quick.first(S.Of(of), Quick.by.loop(Declared.proper(of), of, [value])), Some{one},
      Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Maybe<&2, S.Of(of)>, x => Quick.first(S.Of(of), x), by,
        Quick.by.loop(Declared.proper(of), of, [value]),
        Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.by.loop(Declared.proper(of), of, [value]), by,
          Loops.by_same(Declared.proper(of), of, [value]))),
      got) : {Quick.first(S.Of(of), by) == Some{one} : Maybe<&2, S.Of(of)>}}
  agreed(List<&2, S.Of(of)>, by, Quick.read(of, [value]), [one],
    Turns.read_by_agrees(Declared.proper(of), of, [value], {==}),
    QuickFacts.first_back(S.Of(of), by, one, turned))

# what is known of the members after one, once it was read
def Next(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +more: List<&2, Dict.Member()>,
  +name: String,
  +before: List<&2, S.Named.value(S.Of(of))>,
  +out: List<&2, S.Named.value(S.Of(of))>
) -> Type:
  @+one: S.Of(of) -> @+rest: Ran(of, more, Some{(name, one) <> before}, out) ->
    Each(of, more, (name, one) <> before, out)

# a member, by whether its value was read
def each.one(  # noqa: S009,S010 the steps of one induction, which travel together
  +of: S.Shape,
  +name: String,
  +value: Value.Json,
  +more: List<&2, Dict.Member()>,
  got: Maybe<&2, S.Of(of)>,
  +was: {Quick.first(S.Of(of), Quick.by.loop(Declared.proper(of), of, [value])) == got : Maybe<&2, S.Of(of)>},
  +before: List<&2, S.Named.value(S.Of(of))>,
  +out: List<&2, S.Named.value(S.Of(of))>,
  +turned_out: Ran(of, more, Quick.added(S.Of(of), name, got, Some{before}), out),
  next: Next(of, more, name, before, out)
) -> Each(of, (name, value) <> more, before, out):
  match got:
    case None{}:
      Empty.absurd(Each(of, (name, value) <> more, before, out),
        Bools.impossible(Equal.cong(Maybe<&2, List<&2, S.Named.value(S.Of(of))>>, Bool,
          x => Maybe.is_some(&2, List<&2, S.Named.value(S.Of(of))>, x), None{}, Some{out},
          Equal.trans(Maybe<&2, List<&2, S.Named.value(S.Of(of))>>, None{},
            Quick.turned(S.Named.value(S.Of(of)), Quick.each(of, Declared.proper(of), more, None{})), Some{out},
            Equal.cong(Maybe<&2, List<&2, S.Named.value(S.Of(of))>>, Maybe<&2, List<&2, S.Named.value(S.Of(of))>>,
              x => Quick.turned(S.Named.value(S.Of(of)), x), None{},
              Quick.each(of, Declared.proper(of), more, None{}),
              Equal.sym(Maybe<&2, List<&2, S.Named.value(S.Of(of))>>,
                Quick.each(of, Declared.proper(of), more, None{}), None{},
                none_stays(of, Declared.proper(of), more))),
            turned_out))))
    case Some{+one}:
      %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read(of, value <> S.items(Value.Json, more)),
          Quick.cons(S.Of(of), Quick.first(S.Of(of), Quick.read(of, [value])),
            Quick.read(of, S.items(Value.Json, more))),
          elementwise(of, value, S.items(Value.Json, more)))
        : {after(S.Named.value(S.Of(of)), before,
            Quick.zipped(S.Of(of), name <> S.keys(Value.Json, more), _))
          == Some{out} : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}
      %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read(of, [value]), Some{[one]},
          read.one(of, value, one, was))
        : {after(S.Named.value(S.Of(of)), before,
            Quick.zipped(S.Of(of), name <> S.keys(Value.Json, more),
              Quick.cons(S.Of(of), Quick.first(S.Of(of), _), Quick.read(of, S.items(Value.Json, more)))))
          == Some{out} : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}
      read.rest(of, name, one, S.keys(Value.Json, more), Quick.read(of, S.items(Value.Json, more)),
        before, out, next(one, turned_out))

# what `each` reads, `read` reads
law each_reads:
  for +of: S.Shape
  for +members: List<&2, Dict.Member()>
  for +before: List<&2, S.Named.value(S.Of(of))>
  for +out: List<&2, S.Named.value(S.Of(of))>
  for +turned_out: {Quick.turned(S.Named.value(S.Of(of)),
      Quick.each(of, Declared.proper(of), members, Some{before})) == Some{out}
    : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}
  Each(of, members, before, out)

# by the members
def each_reads(of, members, before, out, turned_out):
  match members:
    case Nil{}:
      %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read(of, Nil{}), Some{Nil{}}, QuickFacts.none_read(of))
        : {after(S.Named.value(S.Of(of)), before, Quick.zipped(S.Of(of), Nil{}, _))
          == Some{out} : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>}
      turned_out
    case Con{Tuple{+name, +value}, +more}:
      each.one(of, name, value, more,
        Quick.first(S.Of(of), Quick.by.loop(Declared.proper(of), of, [value])), {==}, before, out, turned_out,
        one => rest => each_reads(of, more, (name, one) <> before, out, rest))

# --- a map's field ---

# the members read, after none, are the members
law after_none:
  for -A: Data
  for +got: Maybe<&2, List<&2, A>>
  {after(A, Nil{}, got) == got : Maybe<&2, List<&2, A>>}

# by whether they were read
def after_none(A, got):
  match got:
    case None{}:
      {==}
    case Some{_}:
      {==}

# by whether the object has a name once, and each value was read
def agrees.on(
  +of: S.Shape,
  +members: List<&2, Dict.Member()>,
  holds: Bool,
  got: Maybe<&2, List<&2, S.Named.value(S.Of(of))>>,
  +was: {Quick.each(of, Declared.proper(of), members, Some{Nil{}}) == got : Maybe<&2, List<&2, Member.of(of)>>}
) -> Turns.Agrees(List<&2, S.Of(S.Dict{of})>,
    Quick.only(S.Of(S.Dict{of}), Quick.when(S.Of(S.Dict{of}), holds,
      Quick.turned(S.Named.value(S.Of(of)), got))),
    Quick.cons(S.Of(S.Dict{of}), Quick.when(S.Of(S.Dict{of}), holds,
      Quick.zipped(S.Of(of), S.keys(Value.Json, members), Quick.read(of, S.items(Value.Json, members)))),
      Some{Nil{}})):
  match holds got:
    case False{} _:
      Unit{}
    case True{} None{}:
      Unit{}
    case True{} Some{+values}:
      +out = {List.reverse(&2, S.Named.value(S.Of(of)), values) : List<&2, S.Named.value(S.Of(of))>}
      +zipped = {Quick.zipped(S.Of(of), S.keys(Value.Json, members),
        Quick.read(of, S.items(Value.Json, members))) : Maybe<&2, S.Of(S.Dict{of})>}
      +read = {Equal.trans(Maybe<&2, S.Of(S.Dict{of})>, zipped,
          after(S.Named.value(S.Of(of)), Nil{}, zipped), Some{out},
          Equal.sym(Maybe<&2, S.Of(S.Dict{of})>, after(S.Named.value(S.Of(of)), Nil{}, zipped), zipped,
            after_none(S.Named.value(S.Of(of)), zipped)),
          each_reads(of, members, Nil{}, out,
            Equal.cong(Maybe<&2, S.Of(S.Dict{of})>, Maybe<&2, S.Of(S.Dict{of})>,
              x => Quick.turned(S.Named.value(S.Of(of)), x),
              Quick.each(of, Declared.proper(of), members, Some{Nil{}}), Some{values}, was)))
        : {zipped == Some{out} : Maybe<&2, S.Of(S.Dict{of})>}}
      Equal.cong(Maybe<&2, S.Of(S.Dict{of})>, Maybe<&2, List<&2, S.Of(S.Dict{of})>>,
        x => Quick.cons(S.Of(S.Dict{of}), x, Some{Nil{}}), zipped, Some{out}, read)

# what a map's field reads a member at a time, `read` reads
law keyed_agrees:
  for +of: S.Shape
  for +value: Value.Json
  Turns.Agrees(List<&2, S.Of(S.Dict{of})>,
    Quick.only(S.Of(S.Dict{of}), Quick.spread(S.Of(of), value, Json.members(value),
      Quick.each(of, Declared.proper(of), Json.members(value), Some{Nil{}}))),
    Quick.read(S.Dict{of}, [value]))

# by `agrees.on`
def keyed_agrees(of, value):
  +members = {Json.members(value) : List<&2, Dict.Member()>}
  agrees.on(of, members, Bool.and(Json.is_obj(value), Quick.none(Dict.twice(members))),
    Quick.each(of, Declared.proper(of), members, Some{Nil{}}), {==})
