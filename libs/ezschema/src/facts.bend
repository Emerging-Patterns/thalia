# Laws of reading and writing with their proofs, for a proof outside this
# package to import. Those here are guarantees, like the ones under laws/;
# their lemmas are in facts/, and what they are said with in facts/defs/.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ./shape.bend as S
import ./check.bend as Check
import ./declared.bend as Declared
import ./quick.bend as Quick
import ./sure.bend as Sure
import ./facts/defs/reads.bend as Reads
import ./facts/defs/values.bend as Values
import ./facts/bools.bend as Bools
import ./facts/turns.bend as Turns
import ./facts/quick.bend as QuickFacts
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

# what was read quickly, once what there is to read of it is named
law quick_field.at:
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
def quick_field.at(presence, shape, way, got, input, read, agreed):
  match presence read:
    case S.Optional{} None{}:
      {==}
    case S.Needed{} None{}:
      {==}
    case S.Or{_} None{}:
      {==}
    case +presence Some{+values}:
      QuickFacts.field_same.at(presence, shape, way, got, input,
        Quick.held(presence, S.Of(shape), Some{values}),
        Equal.cong(Maybe<&2, List<&2, S.Of(shape)>>,
          Maybe<&2, S.Held(presence, S.Of(shape))>,
          x => Quick.held(presence, S.Of(shape), x),
          Quick.read(shape, Quick.given(S.sent(presence, shape), got)), Some{values}, agreed))

# by whether it was read quickly
def quick_field(presence, shape, way, got, input):
  +values = {Quick.given(S.sent(presence, shape), got) : List<&2, Value.Json>}
  quick_field.at(presence, shape, way, got, input,
    Quick.read.by(Declared.proper(shape), shape, values),
    Turns.read_by_agrees(Declared.proper(shape), shape, values, {==}))

# and so is a value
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

# by whether it was read quickly
def quick_value(shape, way, json):
  quick_value.at(shape, way, json,
    Quick.read.by(Declared.proper(shape), shape, [json]),
    Turns.read_by_agrees(Declared.proper(shape), shape, [json], {==}))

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
