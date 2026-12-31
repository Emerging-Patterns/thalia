# Laws of reading and writing with their proofs, for a proof outside this
# package to import. Those here are guarantees, like the ones under laws/;
# their lemmas are in facts/, and what they are said with in facts/defs/.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ./shape.bend as S
import ./check.bend as Check
import ./number.bend as N
import ./declared.bend as Declared
import ./quick.bend as Quick
import ./sure.bend as Sure
import ./facts/defs/reads.bend as Reads
import ./facts/defs/values.bend as Values
import ./facts/bools.bend as Bools
import ./facts/turns.bend as Turns
import ./facts/quick.bend as QuickFacts
import ./facts/spread.bend as Spread
import ./flat.bend as Flat
import ./facts/flat.bend as FlatFacts
import ./facts/quickflat.bend as Loops
import ./facts/wrote.bend as Wrote
import ./facts/reads.bend as Reading
import ./facts/round_trip.bend as RoundTrip
import ./facts/sound_values.bend as Sound
import ./facts/sure.bend as SureFacts
import ./facts/writes.bend as Writes
import ./facts/objects.bend as _Objects
import ./facts/schemas.bend as _Schemas
import ./facts/walk.bend as _Walks

# --- what is written ---

# LAW: the JSON of a value is read as that value, wherever it is
law value_back:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +way: List<&2, Value.Json>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +fit: {Values.fit(shape, [value]) == True{} : Bool}
  for +plain: {Values.plain(shape, [value]) == True{} : Bool}
  {Check.read(shape, [Check.At{way, S.json(shape, value)}])
    == Check.Good{[value]} : Check.Read<List<&2, S.Of(shape)>>}

# read off what is written of it
def value_back(shape, value, way, proper, fit, plain):
  +ats = {[Check.At{way, S.json(shape, value)}] : List<&2, Check.At>}
  Reading.reads_good(shape, ats, [value], RoundTrip.written(shape, [value], ats,
    proper, fit, plain, Equal.sym(List<&2, Value.Json>,
      S.write(shape, [value]), [S.json(shape, value)],
      Writes.write_one(shape, value))))

# LAW: any value of a sure shape is, whatever it is
law sure_back:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +way: List<&2, Value.Json>
  for +sure: {Sure.sure(shape) == True{} : Bool}
  {Check.read(shape, [Check.At{way, S.json(shape, value)}])
    == Check.Good{[value]} : Check.Read<List<&2, S.Of(shape)>>}

# by value_back, as every value of it fits
def sure_back(shape, value, way, sure):
  +free = Bools.right(Declared.proper(shape), Sure.free(shape), sure)
  value_back(shape, value, way,
    Bools.left(Declared.proper(shape), Sure.free(shape), sure),
    SureFacts.free_fits(shape, [value], free),
    SureFacts.free_plain(shape, [value], free))

# --- what is read quickly ---

# a value read quickly is the value that is read
law quick_value:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +json: Value.Json
  {Quick.value(shape, way, json)
    == Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}]))
    : Check.Read<S.Of(shape)>}

# what was read quickly, once what there is to read of it is named
law quick_value.at:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +json: Value.Json
  for +read: Maybe<&2, List<&2, S.Of(shape)>>
  for agreed: Turns.Agrees(List<&2, S.Of(shape)>, read,
    Quick.read(shape, [json]))
  {Quick.else(S.Of(shape), Quick.first(S.Of(shape), read),
      _u => Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}])))
    == Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}]))
    : Check.Read<S.Of(shape)>}

# by the cases of read, with QuickFacts.value_same.at
def quick_value.at(shape, way, json, read, agreed):
  match read:
    case None{}:
      {==}
    case Some{+values}:
      QuickFacts.value_same.at(shape, way, json,
        Quick.first(S.Of(shape), Some{values}),
        Equal.cong(Maybe<&2, List<&2, S.Of(shape)>>, Maybe<&2, S.Of(shape)>,
          x => Quick.first(S.Of(shape), x), Quick.read(shape, [json]),
          Some{values}, agreed))

# the same, when what is not read quickly is read by `Check.read`
law quick_value.same:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +json: Value.Json
  {Quick.else(S.Of(shape), Quick.first(S.Of(shape), Quick.by.loop(Declared.proper(shape), shape, [json])),
      _u => Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}])))
    == Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}]))
    : Check.Read<S.Of(shape)>}

# by whether it was read quickly
def quick_value.same(shape, way, json):
  +by = {Quick.read.by(Declared.proper(shape), shape, [json]) : Maybe<&2, List<&2, S.Of(shape)>>}
  %Equal.sym(Maybe<&2, List<&2, S.Of(shape)>>, Quick.by.loop(Declared.proper(shape), shape, [json]), by,
      Loops.by_same(Declared.proper(shape), shape, [json]))
    : {Quick.else(S.Of(shape), Quick.first(S.Of(shape), _),
        _u => Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}])))
      == Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}])) : Check.Read<S.Of(shape)>}
  quick_value.at(shape, way, json, by, Turns.read_by_agrees(Declared.proper(shape), shape, [json], {==}))

# by `quick_value.same`, and the loop that reads what `Check.read` does
def quick_value(shape, way, json):
  +at = {[Check.At{way, json}] : List<&2, Check.At>}
  %Equal.sym(Check.Read<List<&2, S.Of(shape)>>, Flat.read(shape, at), Check.read(shape, at),
      FlatFacts.read_same(shape, at))
    : {Quick.else(S.Of(shape), Quick.first(S.Of(shape), Quick.by.loop(Declared.proper(shape), shape, [json])),
        _u => Check.first(S.Of(shape), _))
      == Check.first(S.Of(shape), Check.read(shape, at)) : Check.Read<S.Of(shape)>}
  quick_value.same(shape, way, json)

# --- a list, one value at a time ---

# the only value of one before none is that one
law items.only:
  for -A: Data
  for +one: Check.Read<A>
  {Check.first(A, Check.cons(A, one, Check.Good{Nil{}})) == one
    : Check.Read<A>}

# by whether it was read
def items.only(A, one):
  match one:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

# so it stands before others as itself
law items.first_cons:
  for -A: Data
  for +one: Check.Read<A>
  for +more: Check.Read<List<&2, A>>
  {Check.cons(A, one, more)
    == Check.cons(A, Check.first(A, Check.cons(A, one, Check.Good{Nil{}})), more)
    : Check.Read<List<&2, A>>}

# by `items.only`
def items.first_cons(A, one, more):
  %Equal.sym(Check.Read<A>,
      Check.first(A, Check.cons(A, one, Check.Good{Nil{}})), one,
      items.only(A, one))
    : {Check.cons(A, one, more) == Check.cons(A, _, more)
      : Check.Read<List<&2, A>>}
  {==}

# the values of a list are read one by one, each as it is read alone
law items.apart:
  for +shape: S.Shape
  for +at: Check.At
  for +more: List<&2, Check.At>
  {Check.read(shape, at <> more)
    == Check.cons(S.Of(shape),
      Check.first(S.Of(shape), Check.read(shape, [at])),
      Check.read(shape, more))
    : Check.Read<List<&2, S.Of(shape)>>}

# by the cases of the shape
def items.apart(shape, at, more):
  match shape:
    case S.Str{}:
      items.first_cons(String,
        Check.text(at),
        Check.read(S.Str{}, more))
    case S.One{+names}:
      items.first_cons(String,
        Check.one(names, at),
        Check.read(S.One{names}, more))
    case S.Formed{+form}:
      items.first_cons(String,
        Check.formed(form, at),
        Check.read(S.Formed{form}, more))
    case S.Whole{+least, +most}:
      items.first_cons(U32,
        Check.whole(least, most, at),
        Check.read(S.Whole{least, most}, more))
    case S.Signed{+least, +most}:
      items.first_cons(N.Int,
        Check.signed(least, most, at),
        Check.read(S.Signed{least, most}, more))
    case S.Dec{}:
      items.first_cons(S.Decimal,
        Check.decimal(at),
        Check.read(S.Dec{}, more))
    case S.Flag{}:
      items.first_cons(Bool,
        Check.flag(at),
        Check.read(S.Flag{}, more))
    case S.Obj{}:
      items.first_cons(Value.Json,
        Check.object(at),
        Check.read(S.Obj{}, more))
    case S.Any{}:
      items.first_cons(Value.Json,
        Check.Good{Check.value.of(at)},
        Check.read(S.Any{}, more))
    case S.Many{+of}:
      items.first_cons(List<&2, S.Of(of)>,
        Check.after(List<&2, S.Of(of)>, Check.not.list(at), Check.read(of, Check.items(at))),
        Check.read(S.Many{of}, more))
    case S.Opt{+of}:
      items.first_cons(Maybe<&2, S.Of(of)>,
        Check.perhaps(S.Of(of), Check.read(of, Check.unless.null(at))),
        Check.read(S.Opt{of}, more))
    case S.Named{+name, +of}:
      items.first_cons(S.Of(of),
        Check.first(S.Of(of), Check.read(of, [at])),
        Check.read(S.Named{name, of}, more))
    case S.Strict{+of}:
      items.first_cons(S.Of(of),
        Check.strict(S.Of(of), Check.first(S.Of(of), Check.read(of, [at])), Declared.names(of), at),
        Check.read(S.Strict{of}, more))
    case S.Dict{+of}:
      +members = {Json.members(Check.value.of(at)) : List<&2, Value.Member()>}
      items.first_cons(S.Of(S.Dict{of}),
        Check.map(S.Of(of), at, members, Check.read(of, Check.entries(members, Check.way.of(at)))),
        Check.read(S.Dict{of}, more))
    case S.End{}:
      items.first_cons(Unit,
        Check.after(Unit, Check.not.record(at), Check.Good{Unit{}}),
        Check.read(S.End{}, more))
    case S.Row{+name, +says, +presence, +of, +rest}:
      items.first_cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Check.both(S.Held(presence, S.Of(of)), S.Of(rest),
          Check.own.once(S.Of(of), presence,
            Json.str(name) <> Check.way.of(at), name,
            Check.member(Check.value.of(at), name), at,
            Check.read(of, Check.given(S.sent(presence, of),
              Json.str(name) <> Check.way.of(at),
              Check.member(Check.value.of(at), name)))),
          Check.first(S.Of(rest), Check.read(rest, [at]))),
        Check.read(S.Row{name, says, presence, of, rest}, more))

# nothing to read is read as nothing, whatever the shape
law items.none:
  for +shape: S.Shape
  {Check.read(shape, Nil{}) == Check.Good{Nil{}}
    : Check.Read<List<&2, S.Of(shape)>>}

# by the cases of the shape
def items.none(shape):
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
    case S.Dict{_}:
      {==}
    case S.Strict{_}:
      {==}
    case S.End{}:
      {==}
    case S.Row{_, _, _, _, _}:
      {==}

# what is so of what was read quickly of a value: it is what is read of it
def items.Known(
  +of: S.Shape,
  got: Maybe<&2, S.Of(of)>,
  way: List<&2, Value.Json>,
  value: Value.Json
) -> Type:
  match got:
    case Some{got}:
      {Check.first(S.Of(of), Check.read(of, [Check.At{way, value}]))
        == Check.Good{got} : Check.Read<S.Of(of)>}
    case None{}:
      Unit

# so it is, by `quick_value`
law items.known:
  for +of: S.Shape
  for +got: Maybe<&2, S.Of(of)>
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +same: {Quick.else(S.Of(of), got,
      _u => Check.first(S.Of(of), Check.read(of, [Check.At{way, value}])))
    == Check.first(S.Of(of), Check.read(of, [Check.At{way, value}]))
    : Check.Read<S.Of(of)>}
  items.Known(of, got, way, value)

# by whether it was read quickly
def items.known(of, got, way, value, same):
  match got:
    case Some{got}:
      Equal.sym(Check.Read<S.Of(of)>, Check.Good{got},
        Check.first(S.Of(of), Check.read(of, [Check.At{way, value}])), same)
    case None{}:
      Unit{}

# whether it was tried or not
law items.tried:
  for +try: Bool
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  items.Known(of, Quick.quickly(try, of, Declared.proper(of), value), way, value)

# by whether it was tried
def items.tried(try, of, way, value):
  match try:
    case True{}:
      items.known(of, Quick.first(S.Of(of),
        Quick.by.loop(Declared.proper(of), of, [value])), way, value,
        quick_value.same(of, way, value))
    case False{}:
      Unit{}

# what follows a value's reading, whichever way it was read
law items.told:
  for +of: S.Shape
  for +got: Maybe<&2, S.Of(of)>
  for +value: Value.Json
  for +way: List<&2, Value.Json>
  for +n: U32
  for +more: List<&2, Value.Json>
  for rest: Bool -> Check.Read<List<&2, S.Of(of)>>
  for same: @+again: Bool -> {rest(again)
    == Check.read(of, Check.numbered(more, way, U32.add(n, 1)))
    : Check.Read<List<&2, S.Of(of)>>}
  for known: items.Known(of, got, Json.num(N.digits(n)) <> way, value)
  {Quick.item(of, got, value, way, n, rest)
    == Check.cons(S.Of(of),
      Check.first(S.Of(of), Check.read(of,
        [Check.At{Json.num(N.digits(n)) <> way, value}])),
      Check.read(of, Check.numbered(more, way, U32.add(n, 1))))
    : Check.Read<List<&2, S.Of(of)>>}

# by whether it was read quickly
def items.told(of, got, value, way, n, more, rest, same, known):
  match got:
    case Some{+got}:
      %Equal.sym(Check.Read<S.Of(of)>,
          Check.first(S.Of(of), Check.read(of,
            [Check.At{Json.num(N.digits(n)) <> way, value}])),
          Check.Good{got}, known)
        : {Check.cons(S.Of(of), Check.Good{got}, rest(True{}))
          == Check.cons(S.Of(of), _,
            Check.read(of, Check.numbered(more, way, U32.add(n, 1))))
          : Check.Read<List<&2, S.Of(of)>>}
      Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<List<&2, S.Of(of)>>,
        x => Check.cons(S.Of(of), Check.Good{got}, x), rest(True{}),
        Check.read(of, Check.numbered(more, way, U32.add(n, 1))), same(True{}))
    case None{}:
      +one = {Check.first(S.Of(of), Check.read(of,
        [Check.At{Json.num(N.digits(n)) <> way, value}])) : Check.Read<S.Of(of)>}
      +good = {Quick.good(S.Of(of), one) : Bool}
      Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<List<&2, S.Of(of)>>,
        x => Check.cons(S.Of(of), one, x), rest(good),
        Check.read(of, Check.numbered(more, way, U32.add(n, 1))), same(good))

# the values of a list read one at a time are the values that are read
law items.same:
  for +of: S.Shape
  for +values: List<&2, Value.Json>
  for +way: List<&2, Value.Json>
  for +n: U32
  for +try: Bool
  {Quick.items(of, Declared.proper(of), values, way, n, try)
    == Check.read(of, Check.numbered(values, way, n))
    : Check.Read<List<&2, S.Of(of)>>}

# by the values: each as it is read alone (`items.apart`), then those after it
def items.same(of, values, way, n, try):
  match values:
    case Nil{}:
      Equal.sym(Check.Read<List<&2, S.Of(of)>>, Check.read(of, Nil{}),
        Check.Good{Nil{}}, items.none(of))
    case Con{+value, +more}:
      %Equal.sym(Check.Read<List<&2, S.Of(of)>>,
          Check.read(of, Check.At{Json.num(N.digits(n)) <> way, value}
            <> Check.numbered(more, way, U32.add(n, 1))),
          Check.cons(S.Of(of),
            Check.first(S.Of(of), Check.read(of,
              [Check.At{Json.num(N.digits(n)) <> way, value}])),
            Check.read(of, Check.numbered(more, way, U32.add(n, 1)))),
          items.apart(of, Check.At{Json.num(N.digits(n)) <> way, value},
            Check.numbered(more, way, U32.add(n, 1))))
        : {Quick.items(of, Declared.proper(of), value <> more, way, n, try) == _
          : Check.Read<List<&2, S.Of(of)>>}
      items.told(of, Quick.quickly(try, of, Declared.proper(of), value), value,
        way, n, more,
        again => Quick.items(of, Declared.proper(of), more, way, U32.add(n, 1),
          again),
        again => items.same(of, more, way, U32.add(n, 1), again),
        items.tried(try, of, Json.num(N.digits(n)) <> way, value))

# --- a field ---

# what was read quickly, once what there is to read of it is named
law quick_field.whole:
  for +presence: S.Presence
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +input: Value.Json
  for +read: Maybe<&2, List<&2, S.Of(shape)>>
  for agreed: Turns.Agrees(List<&2, S.Of(shape)>, read,
    Quick.read(shape, Quick.given(S.sent(presence, shape), got)))
  {Quick.else(S.Held(presence, S.Of(shape)),
      Quick.held(presence, S.Of(shape), read),
      _u => Check.field(presence, shape, way, got, input))
    == Check.field(presence, shape, way, got, input)
    : Check.Read<S.Held(presence, S.Of(shape))>}

# by the cases of read, with QuickFacts.field_same.at
def quick_field.whole(presence, shape, way, got, input, read, agreed):
  match presence read:
    case S.Optional{} None{}:
      {==}
    case S.Needed{} None{}:
      {==}
    case S.Or{_} None{}:
      {==}
    case S.Omittable{} None{}:
      {==}
    case +presence Some{+values}:
      QuickFacts.field_same.at(presence, shape, way, got, input,
        Quick.held(presence, S.Of(shape), Some{values}),
        Equal.cong(Maybe<&2, List<&2, S.Of(shape)>>,
          Maybe<&2, S.Held(presence, S.Of(shape))>,
          x => Quick.held(presence, S.Of(shape), x),
          Quick.read(shape, Quick.given(S.sent(presence, shape), got)), Some{values}, agreed))

# no errors found on the way change nothing
law items.after_none:
  for -A: Data
  for +got: Check.Read<A>
  {Check.after(A, Nil{}, got) == got : Check.Read<A>}

# by what was read
def items.after_none(A, got):
  match got:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

# the field of a list that was read, as `Check.field` puts it together
law items.put:
  for +presence: S.Presence
  for +of: S.Shape
  for +read: Check.Read<List<&2, S.Of(of)>>
  {Check.held(presence, List<&2, S.Of(of)>,
      Check.cons(List<&2, S.Of(of)>, read, Check.Good{Nil{}}))
    == Check.after(S.Held(presence, List<&2, S.Of(of)>), Nil{},
      Check.held(presence, List<&2, S.Of(of)>,
        Check.cons(List<&2, S.Of(of)>,
          Check.after(List<&2, S.Of(of)>, Nil{}, read), Check.Good{Nil{}})))
    : Check.Read<S.Held(presence, List<&2, S.Of(of)>)>}

# by `items.after_none`
def items.put(presence, of, read):
  +put = {Check.held(presence, List<&2, S.Of(of)>,
    Check.cons(List<&2, S.Of(of)>, read, Check.Good{Nil{}}))
    : Check.Read<S.Held(presence, List<&2, S.Of(of)>)>}
  %Equal.sym(Check.Read<List<&2, S.Of(of)>>,
      Check.after(List<&2, S.Of(of)>, Nil{}, read), read,
      items.after_none(List<&2, S.Of(of)>, read))
    : {put == Check.after(S.Held(presence, List<&2, S.Of(of)>), Nil{},
      Check.held(presence, List<&2, S.Of(of)>,
        Check.cons(List<&2, S.Of(of)>, _, Check.Good{Nil{}})))
      : Check.Read<S.Held(presence, List<&2, S.Of(of)>)>}
  Equal.sym(Check.Read<S.Held(presence, List<&2, S.Of(of)>)>,
    Check.after(S.Held(presence, List<&2, S.Of(of)>), Nil{}, put), put,
    items.after_none(S.Held(presence, List<&2, S.Of(of)>), put))

# an array is not null
law items.not_null:
  for +value: Value.Json
  for +array: {Json.is_arr(value) == True{} : Bool}
  {Check.is_null(value) == False{} : Bool}

# by the value
def items.not_null(value, array):
  match value:
    case Value.JNull{}:
      Equal.sym(Bool, False{}, True{}, array)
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
    case Value.JObj{_}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# an array's field, whether or not it may be left out
law items.field:
  for +presence: S.Presence
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +input: Value.Json
  for +array: {Json.is_arr(value) == True{} : Bool}
  {Check.held(presence, List<&2, S.Of(of)>,
      Check.cons(List<&2, S.Of(of)>,
        Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
        Check.Good{Nil{}}))
    == Check.field(presence, S.Many{of}, way, Some{value}, input)
    : Check.Read<S.Held(presence, List<&2, S.Of(of)>)>}

# by `items.same`, for each presence
def items.field(presence, of, way, value, input, array):
  match presence:
    case S.Optional{}:
      %Equal.sym(Bool, Check.is_null(value), False{}, items.not_null(value, array))
        : {Check.held(S.Optional{}, List<&2, S.Of(of)>,
        Check.cons(List<&2, S.Of(of)>,
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.Good{Nil{}}))
          == Check.after(S.Held(S.Optional{}, List<&2, S.Of(of)>), Nil{},
            Check.held(S.Optional{}, List<&2, S.Of(of)>, Check.read(S.Many{of},
              Bool.pick(List<&2, Check.At>, _, Nil{}, [Check.At{way, value}]))))
          : Check.Read<S.Held(S.Optional{}, List<&2, S.Of(of)>)>}
      %Equal.sym(List<&2, Value.Json>, Check.not.list(Check.At{way, value}), Nil{},
          QuickFacts.list_told(value, way, array))
        : {Check.held(S.Optional{}, List<&2, S.Of(of)>,
        Check.cons(List<&2, S.Of(of)>,
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.Good{Nil{}}))
          == Check.after(S.Held(S.Optional{}, List<&2, S.Of(of)>), Nil{},
            Check.held(S.Optional{}, List<&2, S.Of(of)>, Check.cons(List<&2, S.Of(of)>,
              Check.after(List<&2, S.Of(of)>, _, Check.read(of, Check.numbered(Json.items(value), way, 0))),
                Check.Good{Nil{}})))
          : Check.Read<S.Held(S.Optional{}, List<&2, S.Of(of)>)>}
      Equal.trans(Check.Read<S.Held(S.Optional{}, List<&2, S.Of(of)>)>,
        Check.held(S.Optional{}, List<&2, S.Of(of)>,
        Check.cons(List<&2, S.Of(of)>,
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.Good{Nil{}})),
        Check.held(S.Optional{}, List<&2, S.Of(of)>,
          Check.cons(List<&2, S.Of(of)>, Check.read(of, Check.numbered(Json.items(value), way, 0)), Check.Good{Nil{}})),
        Check.after(S.Held(S.Optional{}, List<&2, S.Of(of)>), Nil{},
          Check.held(S.Optional{}, List<&2, S.Of(of)>, Check.cons(List<&2, S.Of(of)>,
            Check.after(List<&2, S.Of(of)>, Nil{}, Check.read(of, Check.numbered(Json.items(value), way, 0))),
              Check.Good{Nil{}}))),
        Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<S.Held(S.Optional{}, List<&2, S.Of(of)>)>,
          x => Check.held(S.Optional{}, List<&2, S.Of(of)>,
            Check.cons(List<&2, S.Of(of)>, x, Check.Good{Nil{}})),
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.read(of, Check.numbered(Json.items(value), way, 0)),
          items.same(of, Json.items(value), way, 0, True{})),
        items.put(S.Optional{}, of, Check.read(of, Check.numbered(Json.items(value), way, 0))))
    case S.Omittable{}:
      %Equal.sym(List<&2, Value.Json>, Check.not.list(Check.At{way, value}), Nil{},
          QuickFacts.list_told(value, way, array))
        : {Check.held(S.Omittable{}, List<&2, S.Of(of)>,
        Check.cons(List<&2, S.Of(of)>,
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.Good{Nil{}}))
          == Check.after(S.Held(S.Omittable{}, List<&2, S.Of(of)>), Nil{},
            Check.held(S.Omittable{}, List<&2, S.Of(of)>, Check.cons(List<&2, S.Of(of)>,
              Check.after(List<&2, S.Of(of)>, _, Check.read(of, Check.numbered(Json.items(value), way, 0))),
                Check.Good{Nil{}})))
          : Check.Read<S.Held(S.Omittable{}, List<&2, S.Of(of)>)>}
      Equal.trans(Check.Read<S.Held(S.Omittable{}, List<&2, S.Of(of)>)>,
        Check.held(S.Omittable{}, List<&2, S.Of(of)>,
        Check.cons(List<&2, S.Of(of)>,
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.Good{Nil{}})),
        Check.held(S.Omittable{}, List<&2, S.Of(of)>,
          Check.cons(List<&2, S.Of(of)>, Check.read(of, Check.numbered(Json.items(value), way, 0)), Check.Good{Nil{}})),
        Check.after(S.Held(S.Omittable{}, List<&2, S.Of(of)>), Nil{},
          Check.held(S.Omittable{}, List<&2, S.Of(of)>, Check.cons(List<&2, S.Of(of)>,
            Check.after(List<&2, S.Of(of)>, Nil{}, Check.read(of, Check.numbered(Json.items(value), way, 0))),
              Check.Good{Nil{}}))),
        Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<S.Held(S.Omittable{}, List<&2, S.Of(of)>)>,
          x => Check.held(S.Omittable{}, List<&2, S.Of(of)>,
            Check.cons(List<&2, S.Of(of)>, x, Check.Good{Nil{}})),
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.read(of, Check.numbered(Json.items(value), way, 0)),
          items.same(of, Json.items(value), way, 0, True{})),
        items.put(S.Omittable{}, of, Check.read(of, Check.numbered(Json.items(value), way, 0))))
    case S.Needed{}:
      %Equal.sym(List<&2, Value.Json>, Check.not.list(Check.At{way, value}), Nil{},
          QuickFacts.list_told(value, way, array))
        : {Check.held(S.Needed{}, List<&2, S.Of(of)>,
        Check.cons(List<&2, S.Of(of)>,
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.Good{Nil{}}))
          == Check.after(S.Held(S.Needed{}, List<&2, S.Of(of)>), Nil{},
            Check.held(S.Needed{}, List<&2, S.Of(of)>, Check.cons(List<&2, S.Of(of)>,
              Check.after(List<&2, S.Of(of)>, _, Check.read(of, Check.numbered(Json.items(value), way, 0))),
                Check.Good{Nil{}})))
          : Check.Read<S.Held(S.Needed{}, List<&2, S.Of(of)>)>}
      Equal.trans(Check.Read<S.Held(S.Needed{}, List<&2, S.Of(of)>)>,
        Check.held(S.Needed{}, List<&2, S.Of(of)>,
        Check.cons(List<&2, S.Of(of)>,
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.Good{Nil{}})),
        Check.held(S.Needed{}, List<&2, S.Of(of)>,
          Check.cons(List<&2, S.Of(of)>, Check.read(of, Check.numbered(Json.items(value), way, 0)), Check.Good{Nil{}})),
        Check.after(S.Held(S.Needed{}, List<&2, S.Of(of)>), Nil{},
          Check.held(S.Needed{}, List<&2, S.Of(of)>, Check.cons(List<&2, S.Of(of)>,
            Check.after(List<&2, S.Of(of)>, Nil{}, Check.read(of, Check.numbered(Json.items(value), way, 0))),
              Check.Good{Nil{}}))),
        Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<S.Held(S.Needed{}, List<&2, S.Of(of)>)>,
          x => Check.held(S.Needed{}, List<&2, S.Of(of)>,
            Check.cons(List<&2, S.Of(of)>, x, Check.Good{Nil{}})),
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.read(of, Check.numbered(Json.items(value), way, 0)),
          items.same(of, Json.items(value), way, 0, True{})),
        items.put(S.Needed{}, of, Check.read(of, Check.numbered(Json.items(value), way, 0))))
    case S.Or{+other}:
      %Equal.sym(List<&2, Value.Json>, Check.not.list(Check.At{way, value}), Nil{},
          QuickFacts.list_told(value, way, array))
        : {Check.held(S.Or{other}, List<&2, S.Of(of)>,
        Check.cons(List<&2, S.Of(of)>,
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.Good{Nil{}}))
          == Check.after(S.Held(S.Or{other}, List<&2, S.Of(of)>), Nil{},
            Check.held(S.Or{other}, List<&2, S.Of(of)>, Check.cons(List<&2, S.Of(of)>,
              Check.after(List<&2, S.Of(of)>, _, Check.read(of, Check.numbered(Json.items(value), way, 0))),
                Check.Good{Nil{}})))
          : Check.Read<S.Held(S.Or{other}, List<&2, S.Of(of)>)>}
      Equal.trans(Check.Read<S.Held(S.Or{other}, List<&2, S.Of(of)>)>,
        Check.held(S.Or{other}, List<&2, S.Of(of)>,
        Check.cons(List<&2, S.Of(of)>,
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.Good{Nil{}})),
        Check.held(S.Or{other}, List<&2, S.Of(of)>,
          Check.cons(List<&2, S.Of(of)>, Check.read(of, Check.numbered(Json.items(value), way, 0)), Check.Good{Nil{}})),
        Check.after(S.Held(S.Or{other}, List<&2, S.Of(of)>), Nil{},
          Check.held(S.Or{other}, List<&2, S.Of(of)>, Check.cons(List<&2, S.Of(of)>,
            Check.after(List<&2, S.Of(of)>, Nil{}, Check.read(of, Check.numbered(Json.items(value), way, 0))),
              Check.Good{Nil{}}))),
        Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<S.Held(S.Or{other}, List<&2, S.Of(of)>)>,
          x => Check.held(S.Or{other}, List<&2, S.Of(of)>,
            Check.cons(List<&2, S.Of(of)>, x, Check.Good{Nil{}})),
          Quick.items(of, Declared.proper(of), Json.items(value), way, 0, True{}),
          Check.read(of, Check.numbered(Json.items(value), way, 0)),
          items.same(of, Json.items(value), way, 0, True{})),
        items.put(S.Or{other}, of, Check.read(of, Check.numbered(Json.items(value), way, 0))))

# a field read quickly is the field that is read
law quick_field:
  for +presence: S.Presence
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +input: Value.Json
  {Quick.field(presence, shape, way, got, input)
    == Check.field(presence, shape, way, got, input)
    : Check.Read<S.Held(presence, S.Of(shape))>}

# a field read as a whole, by whether it was read quickly
law items.whole:
  for +presence: S.Presence
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +input: Value.Json
  {Quick.whole.field(presence, shape, way, got, input)
    == Check.field(presence, shape, way, got, input)
    : Check.Read<S.Held(presence, S.Of(shape))>}

# by `quick_field.whole`, and the loops that read what the readers do
def items.whole(presence, shape, way, got, input):
  +values = {Quick.given(S.sent(presence, shape), got) : List<&2, Value.Json>}
  +by = {Quick.read.by(Declared.proper(shape), shape, values) : Maybe<&2, List<&2, S.Of(shape)>>}
  +field = {Check.field(presence, shape, way, got, input) : Check.Read<S.Held(presence, S.Of(shape))>}
  %Equal.sym(Check.Read<S.Held(presence, S.Of(shape))>, Flat.field(presence, shape, way, got, input), field,
      FlatFacts.field_same(presence, shape, way, got, input))
    : {Quick.else(S.Held(presence, S.Of(shape)),
        Quick.held(presence, S.Of(shape), Quick.by.loop(Declared.proper(shape), shape, values)), _u => _)
      == field : Check.Read<S.Held(presence, S.Of(shape))>}
  %Equal.sym(Maybe<&2, List<&2, S.Of(shape)>>, Quick.by.loop(Declared.proper(shape), shape, values), by,
      Loops.by_same(Declared.proper(shape), shape, values))
    : {Quick.else(S.Held(presence, S.Of(shape)), Quick.held(presence, S.Of(shape), _), _u => field)
      == field : Check.Read<S.Held(presence, S.Of(shape))>}
  quick_field.whole(presence, shape, way, got, input, by,
    Turns.read_by_agrees(Declared.proper(shape), shape, values, {==}))

# a list's field, by whether it is an array
law items.many:
  for +array: Bool
  for +presence: S.Presence
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +input: Value.Json
  for +array_is: {Json.is_arr(value) == array : Bool}
  {Quick.many(array, presence, of, way, value, input)
    == Check.field(presence, S.Many{of}, way, Some{value}, input)
    : Check.Read<S.Held(presence, List<&2, S.Of(of)>)>}

# by `items.field` for an array, and as a whole for any other
def items.many(array, presence, of, way, value, input, array_is):
  match array:
    case True{}:
      +values = {Json.items(value) : List<&2, Value.Json>}
      +items = {Quick.items(of, Declared.proper(of), values, way, 0, True{}) : Check.Read<List<&2, S.Of(of)>>}
      +looped = {Quick.items.loop(of, Declared.proper(of), values, way, 0, True{}, Check.Good{Nil{}})
        : Check.Read<List<&2, S.Of(of)>>}
      +same = {Equal.trans(Check.Read<List<&2, S.Of(of)>>, looped, FlatFacts.join(S.Of(of), Check.Good{Nil{}}, items),
          items, Loops.items_loop(of, Declared.proper(of), values, way, 0, True{}, Check.Good{Nil{}}),
          FlatFacts.join_none(S.Of(of), items)) : {looped == items : Check.Read<List<&2, S.Of(of)>>}}
      %Equal.sym(Check.Read<List<&2, S.Of(of)>>, looped, items, same)
        : {Check.held(presence, List<&2, S.Of(of)>, Check.cons(List<&2, S.Of(of)>, _, Check.Good{Nil{}}))
          == Check.field(presence, S.Many{of}, way, Some{value}, input)
          : Check.Read<S.Held(presence, List<&2, S.Of(of)>)>}
      items.field(presence, of, way, value, input, array_is)
    case False{}:
      items.whole(presence, S.Many{of}, way, Some{value}, input)

# an object is given as it is
law items.given:
  for +presence: S.Presence
  for +value: Value.Json
  for +object: {Json.is_obj(value) == True{} : Bool}
  {Quick.given(presence, Some{value}) == [value] : List<&2, Value.Json>}

# by the presence; only one that may be left out looks for a null
def items.given(presence, value, object):
  match presence:
    case S.Optional{}:
      match value:
        case Value.JNull{}:
          Empty.absurd({Quick.given(S.Optional{}, Some{Value.JNull{}}) == [Value.JNull{}] : List<&2, Value.Json>},
            Bools.impossible(object))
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
        case Value.JObj{_}:
          {==}
        case Value.JCons{_, _}:
          {==}
        case Value.JPair{_, _, _}:
          {==}
        case Value.JSpan{_, _}:
          {==}
        case Value.JBind{_, _, _, _}:
          {==}
    case S.Needed{}:
      {==}
    case S.Or{_}:
      {==}
    case S.Omittable{}:
      {==}

# a map's field, by whether it is an object
law items.keyed:
  for +object: Bool
  for +presence: S.Presence
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +input: Value.Json
  for +object_is: {Json.is_obj(value) == object : Bool}
  {Quick.keyed(object, presence, of, way, value, input)
    == Check.field(presence, S.Dict{of}, way, Some{value}, input)
    : Check.Read<S.Held(presence, S.Of(S.Dict{of}))>}

# by `Spread.keyed_agrees` for an object, and as a whole for any other
def items.keyed(object, presence, of, way, value, input, object_is):
  match object:
    case True{}:
      +read = {Quick.only(S.Of(S.Dict{of}), Quick.spread(S.Of(of), value, Json.members(value),
        Quick.each(of, Declared.proper(of), Json.members(value), Some{Nil{}})))
        : Maybe<&2, List<&2, S.Of(S.Dict{of})>>}
      +given = {Quick.given(S.sent(presence, S.Dict{of}), Some{value}) : List<&2, Value.Json>}
      +field = {Check.field(presence, S.Dict{of}, way, Some{value}, input)
        : Check.Read<S.Held(presence, S.Of(S.Dict{of}))>}
      %Equal.sym(Check.Read<S.Held(presence, S.Of(S.Dict{of}))>,
          Flat.field(presence, S.Dict{of}, way, Some{value}, input), field,
          FlatFacts.field_same(presence, S.Dict{of}, way, Some{value}, input))
        : {Quick.else(S.Held(presence, S.Of(S.Dict{of})), Quick.held(presence, S.Of(S.Dict{of}), read), _u => _)
          == field : Check.Read<S.Held(presence, S.Of(S.Dict{of}))>}
      agreed = {Spread.keyed_agrees(of, value)
        : Turns.Agrees(List<&2, S.Of(S.Dict{of})>, read, Quick.read(S.Dict{of}, [value]))}
      quick_field.whole(presence, S.Dict{of}, way, Some{value}, input, read,
        %Equal.sym(List<&2, Value.Json>, given, [value],
            items.given(S.sent(presence, S.Dict{of}), value, object_is))
          : Turns.Agrees(List<&2, S.Of(S.Dict{of})>, read, Quick.read(S.Dict{of}, _))
        agreed)
    case False{}:
      items.whole(presence, S.Dict{of}, way, Some{value}, input)

# by the shape and what was given
def quick_field(presence, shape, way, got, input):
  match shape got:
    case S.Many{+of} Some{+value}:
      items.many(Json.is_arr(value), presence, of, way, value, input, {==})
    case S.Dict{+of} Some{+value}:
      items.keyed(Json.is_obj(value), presence, of, way, value, input, {==})
    case S.Many{+of} None{}:
      items.whole(presence, S.Many{of}, way, None{}, input)
    case S.Str{} +got:
      items.whole(presence, S.Str{}, way, got, input)
    case S.One{+names} +got:
      items.whole(presence, S.One{names}, way, got, input)
    case S.Formed{+form} +got:
      items.whole(presence, S.Formed{form}, way, got, input)
    case S.Whole{+low, +high} +got:
      items.whole(presence, S.Whole{low, high}, way, got, input)
    case S.Signed{+low, +high} +got:
      items.whole(presence, S.Signed{low, high}, way, got, input)
    case S.Dec{} +got:
      items.whole(presence, S.Dec{}, way, got, input)
    case S.Flag{} +got:
      items.whole(presence, S.Flag{}, way, got, input)
    case S.Opt{+of} +got:
      items.whole(presence, S.Opt{of}, way, got, input)
    case S.Named{+name, +of} +got:
      items.whole(presence, S.Named{name, of}, way, got, input)
    case S.Strict{+of} +got:
      items.whole(presence, S.Strict{of}, way, got, input)
    case S.Dict{+of} None{}:
      items.whole(presence, S.Dict{of}, way, None{}, input)
    case S.Obj{} +got:
      items.whole(presence, S.Obj{}, way, got, input)
    case S.Any{} +got:
      items.whole(presence, S.Any{}, way, got, input)
    case S.End{} +got:
      items.whole(presence, S.End{}, way, got, input)
    case S.Row{+name, +says, +inner, +of, +rest} +got:
      items.whole(presence, S.Row{name, says, inner, of, rest}, way, got, input)

# --- what is read ---

# what is read fits, and is all there is
law read_whole:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +values: List<&2, S.Of(shape)>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +good: {Check.read(shape, ats) == Check.Good{values}
    : Check.Read<List<&2, S.Of(shape)>>}
  {Sound.all_fit(ats, shape, values) == True{} : Bool}

# by what is so of whatever is read
def read_whole(shape, ats, values, proper, good):
  %good : {Reads.sound(List<&2, S.Of(shape)>,
    xx => Sound.all_fit(ats, shape, xx), _) == True{} : Bool}
  Sound.read_sound(shape, ats, proper)

# LAW: what is read fits its shape
law read_fits:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +values: List<&2, S.Of(shape)>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +good: {Check.read(shape, ats) == Check.Good{values}
    : Check.Read<List<&2, S.Of(shape)>>}
  {Values.fit(shape, values) == True{} : Bool}

# the second half of what is read
def read_fits(shape, ats, values, proper, good):
  Bools.right(Reads.as_many(S.Of(shape), ats, values),
    Values.fit(shape, values), read_whole(shape, ats, values, proper, good))

# LAW: there are as many values as there was JSON for them
law read_all:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +values: List<&2, S.Of(shape)>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +good: {Check.read(shape, ats) == Check.Good{values}
    : Check.Read<List<&2, S.Of(shape)>>}
  {Reads.as_many(S.Of(shape), ats, values) == True{} : Bool}

# the first half of it
def read_all(shape, ats, values, proper, good):
  Bools.left(Reads.as_many(S.Of(shape), ats, values),
    Values.fit(shape, values), read_whole(shape, ats, values, proper, good))

# LAW: something is told of whatever is not read
law wrong_told:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +errors: List<&2, Value.Json>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +wrong: {Check.read(shape, ats) == Check.Wrong{errors}
    : Check.Read<List<&2, S.Of(shape)>>}
  {Reads.told(errors) == True{} : Bool}

# by what is so of whatever is read
def wrong_told(shape, ats, errors, proper, wrong):
  %wrong : {Reads.sound(List<&2, S.Of(shape)>,
    xx => Sound.all_fit(ats, shape, xx), _) == True{} : Bool}
  Sound.read_sound(shape, ats, proper)

# --- fields ---

# a value that has to be there is read as it was written
law value_there:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +way: List<&2, Value.Json>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +fit: {Values.fit(shape, [value]) == True{} : Bool}
  for +plain: {Values.plain(shape, [value]) == True{} : Bool}
  {Check.after(S.Of(shape), Nil{}, Check.first(S.Of(shape),
    Check.read(shape, [Check.At{way, S.json(shape, value)}])))
    == Check.Good{value} : Check.Read<S.Of(shape)>}

# the first of what is read back
def value_there(shape, value, way, proper, fit, plain):
  Equal.cong(Check.Read<List<&2, S.Of(shape)>>, Check.Read<S.Of(shape)>,
    xx => Check.after(S.Of(shape), Nil{}, Check.first(S.Of(shape), xx)),
    Check.read(shape, [Check.At{way, S.json(shape, value)}]),
    Check.Good{[value]}, value_back(shape, value, way, proper, fit, plain))

# LAW: an optional field that is missing is None
law missing_none:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  {Check.field(S.Optional{}, shape, way, None{}, input) == Check.Good{None{}}
    : Check.Read<Maybe<&2, S.Of(shape)>>}

# nothing is given of a member that isn't there
def none_sent(
  nullable: Bool,
  +way: List<&2, Value.Json>
) -> {Check.given(Bool.pick(S.Presence, nullable, S.Needed{}, S.Optional{}), way, None{}) == Nil{}
    : List<&2, Check.At>}:
  match nullable:
    case True{}:
      {==}
    case False{}:
      {==}

# nothing is read of it
def missing_none(shape, way, _input):
  %Equal.sym(List<&2, Check.At>, Check.given(S.sent(S.Optional{}, shape), way, None{}), Nil{},
      none_sent(S.nullable(shape), way)) :
    {Check.after(Maybe<&2, S.Of(shape)>, Nil{}, Check.perhaps(S.Of(shape), Check.read(shape, _)))
      == Check.Good{None{}} : Check.Read<Maybe<&2, S.Of(shape)>>}
  Equal.cong(Check.Read<List<&2, S.Of(shape)>>,
    Check.Read<Maybe<&2, S.Of(shape)>>,
    xx => Check.after(Maybe<&2, S.Of(shape)>, Nil{},
      Check.perhaps(S.Of(shape), xx)),
    Check.read(shape, Nil{}), Check.Good{Nil{}}, Reading.read_none(shape))

# a null is read as no value of a nullable
def null_read(
  +shape: S.Shape,
  +way: List<&2, Value.Json>
) -> {Check.read(S.Opt{shape}, [Check.At{way, Value.JNull{}}]) == Check.Good{[None{}]}
    : Check.Read<List<&2, Maybe<&2, S.Of(shape)>>>}:
  %Equal.sym(Check.Read<List<&2, S.Of(shape)>>, Check.read(shape, Nil{}), Check.Good{Nil{}},
      Reading.read_none(shape)) :
    {Check.cons(Maybe<&2, S.Of(shape)>, Check.perhaps(S.Of(shape), _), Check.read(S.Opt{shape}, Nil{}))
      == Check.Good{[None{}]} : Check.Read<List<&2, Maybe<&2, S.Of(shape)>>>}
  %Equal.sym(Check.Read<List<&2, Maybe<&2, S.Of(shape)>>>, Check.read(S.Opt{shape}, Nil{}), Check.Good{Nil{}},
      Reading.read_none(S.Opt{shape})) :
    {Check.cons(Maybe<&2, S.Of(shape)>, Check.Good{None{}}, _) == Check.Good{[None{}]}
      : Check.Read<List<&2, Maybe<&2, S.Of(shape)>>>}
  {==}

# so an optional nullable field holds it
def null_there(
  +shape: S.Shape,
  +way: List<&2, Value.Json>
) -> {Check.after(Maybe<&2, Maybe<&2, S.Of(shape)>>, Nil{}, Check.perhaps(Maybe<&2, S.Of(shape)>,
    Check.read(S.Opt{shape}, [Check.At{way, Value.JNull{}}]))) == Check.Good{Some{None{}}}
    : Check.Read<Maybe<&2, Maybe<&2, S.Of(shape)>>>}:
  %Equal.sym(Check.Read<List<&2, Maybe<&2, S.Of(shape)>>>, Check.read(S.Opt{shape}, [Check.At{way, Value.JNull{}}]),
      Check.Good{[None{}]}, null_read(shape, way)) :
    {Check.after(Maybe<&2, Maybe<&2, S.Of(shape)>>, Nil{}, Check.perhaps(Maybe<&2, S.Of(shape)>, _))
      == Check.Good{Some{None{}}} : Check.Read<Maybe<&2, Maybe<&2, S.Of(shape)>>>}
  {==}

# and by a name too
def null_there_named(
  +name: String,
  +shape: S.Shape,
  +way: List<&2, Value.Json>
) -> {Check.after(Maybe<&2, Maybe<&2, S.Of(shape)>>, Nil{}, Check.perhaps(Maybe<&2, S.Of(shape)>,
    Check.read(S.Named{name, S.Opt{shape}}, [Check.At{way, Value.JNull{}}]))) == Check.Good{Some{None{}}}
    : Check.Read<Maybe<&2, Maybe<&2, S.Of(shape)>>>}:
  %Equal.sym(Check.Read<List<&2, Maybe<&2, S.Of(shape)>>>, Check.read(S.Opt{shape}, [Check.At{way, Value.JNull{}}]),
      Check.Good{[None{}]}, null_read(shape, way)) :
    {Check.after(Maybe<&2, Maybe<&2, S.Of(shape)>>, Nil{}, Check.perhaps(Maybe<&2, S.Of(shape)>,
      Check.cons(Maybe<&2, S.Of(shape)>, Check.first(Maybe<&2, S.Of(shape)>, _),
        Check.read(S.Named{name, S.Opt{shape}}, Nil{})))) == Check.Good{Some{None{}}}
      : Check.Read<Maybe<&2, Maybe<&2, S.Of(shape)>>>}
  %Equal.sym(Check.Read<List<&2, Maybe<&2, S.Of(shape)>>>, Check.read(S.Named{name, S.Opt{shape}}, Nil{}),
      Check.Good{Nil{}}, Reading.read_none(S.Named{name, S.Opt{shape}})) :
    {Check.after(Maybe<&2, Maybe<&2, S.Of(shape)>>, Nil{}, Check.perhaps(Maybe<&2, S.Of(shape)>,
      Check.cons(Maybe<&2, S.Of(shape)>, Check.Good{None{}}, _))) == Check.Good{Some{None{}}}
      : Check.Read<Maybe<&2, Maybe<&2, S.Of(shape)>>>}
  {==}

# in any other a null is nothing
def null_unset(
  +shape: S.Shape,
  +way: List<&2, Value.Json>,
  plain: {S.nullable(shape) == False{} : Bool}
) -> {Check.after(Maybe<&2, S.Of(shape)>, Nil{}, Check.perhaps(S.Of(shape),
    Check.read(shape, Check.given(S.sent(S.Optional{}, shape), way, Some{Value.JNull{}}))))
    == Check.Good{None{}} : Check.Read<Maybe<&2, S.Of(shape)>>}:
  %Equal.sym(Bool, S.nullable(shape), False{}, plain) :
    {Check.after(Maybe<&2, S.Of(shape)>, Nil{}, Check.perhaps(S.Of(shape), Check.read(shape,
      Check.given(Bool.pick(S.Presence, _, S.Needed{}, S.Optional{}), way, Some{Value.JNull{}}))))
      == Check.Good{None{}} : Check.Read<Maybe<&2, S.Of(shape)>>}
  %Equal.sym(Check.Read<List<&2, S.Of(shape)>>, Check.read(shape, Nil{}), Check.Good{Nil{}},
      Reading.read_none(shape)) :
    {Check.after(Maybe<&2, S.Of(shape)>, Nil{}, Check.perhaps(S.Of(shape), _)) == Check.Good{None{}}
      : Check.Read<Maybe<&2, S.Of(shape)>>}
  {==}

# LAW: one with a default is that
law missing_default:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +fit: {Values.fit(shape, [value]) == True{} : Bool}
  for +plain: {Values.plain(shape, [value]) == True{} : Bool}
  {Check.field(S.Or{S.json(shape, value)}, shape, way, None{}, input)
    == Check.Good{value} : Check.Read<S.Of(shape)>}

# the default is read in its place
def missing_default(shape, value, way, _input, proper, fit, plain):
  value_there(shape, value, way, proper, fit, plain)

# LAW: one that has to be there is told of, by the way to it
law missing_told:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  {Check.field(S.Needed{}, shape, way, None{}, input)
    == Check.Wrong{[Check.missing(way, input)]} : Check.Read<S.Of(shape)>}

# nothing is read of it, and it is told
def missing_told(shape, way, input):
  +wrong = {[Check.missing(way, input)] : List<&2, Value.Json>}
  Equal.cong(Check.Read<List<&2, S.Of(shape)>>, Check.Read<S.Of(shape)>,
    xx => Check.after(S.Of(shape), wrong, Check.first(S.Of(shape), xx)),
    Check.read(shape, Nil{}), Check.Good{Nil{}}, Reading.read_none(shape))

# LAW: one that is there is the value that was written
law there_read:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +fit: {Values.fit(shape, [value]) == True{} : Bool}
  for +plain: {Values.plain(shape, [value]) == True{} : Bool}
  {Check.field(S.Needed{}, shape, way, Some{S.json(shape, value)}, input)
    == Check.Good{value} : Check.Read<S.Of(shape)>}

# it is read as it was written
def there_read(shape, value, way, _input, proper, fit, plain):
  value_there(shape, value, way, proper, fit, plain)

# --- writing by a loop ---

# what the loop writes of a value is what `S.json` does
law written_same:
  for +shape: S.Shape
  for +value: S.Of(shape)
  {Flat.json(shape, value) == S.json(shape, value) : Value.Json}

# by `Wrote.json_same`
def written_same(shape, value):
  Wrote.json_same(shape, value)
