# What was written of values says these values, for every shape.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./defs/reads.bend as Defs
import ./defs/values.bend as Values
import ../number.bend as N
import ../shape.bend as S
import ../check.bend as Check
import ../declared.bend as Declared
import ./bools.bend as Bools
import ./cells.bend as Cells
import ./leaves.bend as Leaves
import ./map.bend as Map
import ../dict.bend as Dict
import ./reads.bend as Reads
import ./rows.bend as Rows
import ./strict.bend as Strict
import ./text.bend as Text
import ./turns.bend as Turns
import ./writes.bend as Writes
import ../form.bend as Form

# the values that are read, without the way to them
def values.of(ats: List<&2, Check.At>) -> List<&2, Value.Json>:
  match ats:
    case Nil{}:
      Nil{}
    case Con{Check.At{_, value}, more}:
      value <> values.of(more)

# numbering a list changes no value
law numbered_same:
  for +values: List<&2, Value.Json>
  for +way: List<&2, Value.Json>
  for +nn: U32
  {values.of(Check.numbered(values, way, nn)) == values : List<&2, Value.Json>}

# by induction on values
def numbered_same(values, way, nn):
  match values:
    case Nil{}:
      {==}
    case Con{+value, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, xx => value <> xx,
        values.of(Check.numbered(more, way, U32.add(nn, 1))), more,
        numbered_same(more, way, U32.add(nn, 1)))

# an array's items are the values it was made of
law items_same:
  for +values: List<&2, Value.Json>
  for +way: List<&2, Value.Json>
  {values.of(Check.items(Check.At{way, Json.arr(values)})) == values
    : List<&2, Value.Json>}

# from numbered_same and Cells.items_of
def items_same(values, way):
  Equal.trans(List<&2, Value.Json>,
    values.of(Check.numbered(Json.items(Json.arr(values)), way, 0)),
    Json.items(Json.arr(values)), values,
    numbered_same(Json.items(Json.arr(values)), way, 0),
    Cells.items_of(values))

# what is read of a value there may be is that value, or none for a null
law perhaps_same:
  for +values: List<&2, Value.Json>
  for +way: List<&2, Value.Json>
  for +short: {Writes.short(values) == True{} : Bool}
  for +told: {Values.told(values) == True{} : Bool}
  {values.of(Check.unless.null(Check.At{way, S.head(values)})) == values
    : List<&2, Value.Json>}

# by the cases of values, with Bools.not_true and Bools.impossible
def perhaps_same(values, way, short, told):
  match values:
    case Nil{}:
      {==}
    case Con{+value, Nil{}}:
      Equal.cong(Bool, List<&2, Value.Json>,
        xx => values.of(Bool.pick(List<&2, Check.At>, xx, Nil{},
          [Check.At{way, value}])), Check.is_null(value), False{},
        Bools.not_true(Check.is_null(value), told))
    case Con{+value, Con{+next, +more}}:
      Empty.absurd({values.of(Check.unless.null(Check.At{way, value}))
        == value <> next <> more : List<&2, Value.Json>},
        Bools.impossible(short))

# --- a field in its record ---

# what an object is made of
def inside(obj: Value.Json) -> Value.Json:  # noqa: L001 only proofs read it
  match obj:
    case Value.JObj{members}:
      members
    case _:
      Value.JNil{}

# an object is its members
law is_inside:
  for +obj: Value.Json
  for +hh: {Json.is_obj(obj) == True{} : Bool}
  {Value.JObj{inside(obj)} == obj : Value.Json}

# by the cases of obj, with Bools.impossible
def is_inside(obj, hh):
  match obj:
    case Value.JNull{}:
      Empty.absurd({Value.JObj{Value.JNil{}} == Value.JNull{}
        : Value.Json}, Bools.impossible(hh))
    case Value.JBool{+aa}:
      Empty.absurd({Value.JObj{Value.JNil{}} == Value.JBool{aa}
        : Value.Json}, Bools.impossible(hh))
    case Value.JNum{+aa}:
      Empty.absurd({Value.JObj{Value.JNil{}} == Value.JNum{aa}
        : Value.Json}, Bools.impossible(hh))
    case Value.JStr{+aa}:
      Empty.absurd({Value.JObj{Value.JNil{}} == Value.JStr{aa}
        : Value.Json}, Bools.impossible(hh))
    case Value.JArr{+aa}:
      Empty.absurd({Value.JObj{Value.JNil{}} == Value.JArr{aa}
        : Value.Json}, Bools.impossible(hh))
    case Value.JObj{+aa}:
      {==}
    case Value.JNil{}:
      Empty.absurd({Value.JObj{Value.JNil{}} == Value.JNil{}
        : Value.Json}, Bools.impossible(hh))
    case Value.JCons{+aa, +bb}:
      Empty.absurd({Value.JObj{Value.JNil{}} == Value.JCons{aa, bb}
        : Value.Json}, Bools.impossible(hh))
    case Value.JPair{+aa, +bb, +cc}:
      Empty.absurd({Value.JObj{Value.JNil{}} == Value.JPair{aa, bb, cc}
        : Value.Json}, Bools.impossible(hh))
    case Value.JSpan{+aa, +bb}:
      Empty.absurd({Value.JObj{Value.JNil{}} == Value.JSpan{aa, bb}
        : Value.Json}, Bools.impossible(hh))
    case Value.JBind{+aa, +bb, +cc, +dd}:
      Empty.absurd({Value.JObj{Value.JNil{}} == Value.JBind{aa, bb, cc, dd}
        : Value.Json}, Bools.impossible(hh))

# nothing there is nothing to read, however it is read
law none_given:
  for +nullable: Bool
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +none: {got == None{} : Maybe<&2, Value.Json>}
  {values.of(Check.given(
    Bool.pick(S.Presence, nullable, S.Needed{}, S.Optional{}), way, got)) == Nil{}
    : List<&2, Value.Json>}

# by the cases of nullable
def none_given(nullable, way, got, none):
  match nullable:
    case True{}:
      Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
        xx => values.of(Check.given(S.Needed{}, way, xx)), got, None{}, none)
    case False{}:
      Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
        xx => values.of(Check.given(S.Optional{}, way, xx)), got, None{}, none)

# the same of a field that may be left out, which a null doesn't leave out
def left_given(
  +way: List<&2, Value.Json>,
  got: Maybe<&2, Value.Json>,
  none: {got == None{} : Maybe<&2, Value.Json>}
) -> {values.of(Check.given(S.Omittable{}, way, got)) == Nil{} : List<&2, Value.Json>}:
  Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
    xx => values.of(Check.given(S.Omittable{}, way, xx)), got, None{}, none)

# what an optional field has is read, a null too when it may be one
law optional_given:
  for +nullable: Bool
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +got: Maybe<&2, Value.Json>
  for +there: {got == Some{value} : Maybe<&2, Value.Json>}
  for +told: {Bool.or(nullable, Values.told([value])) == True{} : Bool}
  {values.of(Check.given(
    Bool.pick(S.Presence, nullable, S.Needed{}, S.Optional{}), way, got))
    == [value] : List<&2, Value.Json>}

# by the cases of nullable, with perhaps_same
def optional_given(nullable, way, value, got, there, told):
  match nullable:
    case True{}:
      Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
        xx => values.of(Check.given(S.Needed{}, way, xx)), got, Some{value},
        there)
    case False{}:
      Equal.trans(List<&2, Value.Json>,
        values.of(Check.given(S.Optional{}, way, got)),
        values.of(Check.unless.null(Check.At{way, value})), [value],
        Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
          xx => values.of(Check.given(S.Optional{}, way, xx)), got, Some{value},
          there),
        perhaps_same([value], way, {==}, told))

# what a record gives for its first field is what was written of it
law given_same:
  for +presence: S.Presence
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +name: String
  for +values: List<&2, Value.Json>
  for +members: Value.Json
  for +short: {Writes.short(values) == True{} : Bool}
  for +told: {Values.told.in(presence, of, values) == True{} : Bool}
  for +there: {Writes.there(presence, values) == True{} : Bool}
  for +past: {Cells.lookup(members, name) == None{} : Maybe<&2, Value.Json>}
  {values.of(Check.given(S.sent(presence, of), way,
    Check.member(S.put(name, values, Value.JObj{members}), name))) == values
    : List<&2, Value.Json>}

# by the cases of presence and values, with Bools.impossible, Cells.member_here
# and perhaps_same
def given_same(presence, of, way, name, values, members, short, told, there, past):
  match presence values:
    case S.Optional{} Nil{}:
      none_given(S.nullable(of), way, Cells.lookup(members, name), past)
    case S.Omittable{} Nil{}:
      left_given(way, Cells.lookup(members, name), past)
    case S.Omittable{} Con{+value, Nil{}}:
      Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
        xx => values.of(Check.given(S.Omittable{}, way, xx)),
        Cells.lookup(Value.JPair{name, value, members}, name), Some{value},
        Cells.member_here(name, value, members))
    case S.Needed{} Nil{}:
      Empty.absurd({values.of(Check.given(S.Needed{}, way,
        Cells.lookup(members, name))) == Nil{} : List<&2, Value.Json>},
        Bools.impossible(there))
    case S.Or{+other} Nil{}:
      Empty.absurd({values.of(Check.given(S.Or{other}, way,
        Cells.lookup(members, name))) == Nil{} : List<&2, Value.Json>},
        Bools.impossible(there))
    case S.Optional{} Con{+value, Nil{}}:
      optional_given(S.nullable(of), way, value,
        Cells.lookup(Value.JPair{name, value, members}, name),
        Cells.member_here(name, value, members), told)
    case S.Needed{} Con{+value, Nil{}}:
      Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
        xx => values.of(Check.given(S.Needed{}, way, xx)),
        Cells.lookup(Value.JPair{name, value, members}, name), Some{value},
        Cells.member_here(name, value, members))
    case S.Or{+other} Con{+value, Nil{}}:
      Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
        xx => values.of(Check.given(S.Or{other}, way, xx)),
        Cells.lookup(Value.JPair{name, value, members}, name), Some{value},
        Cells.member_here(name, value, members))
    case +presence Con{+value, Con{+next, +more}}:
      Empty.absurd({values.of(Check.given(S.sent(presence, of), way,
        Check.member(S.put(name, value <> next <> more, Value.JObj{members}),
          name))) == value <> next <> more : List<&2, Value.Json>},
        Bools.impossible(short))

# and it isn't lacking
law not_lacking:
  for +presence: S.Presence
  for +way: List<&2, Value.Json>
  for +name: String
  for +values: List<&2, Value.Json>
  for +members: Value.Json
  for +there: {Writes.there(presence, values) == True{} : Bool}
  {Defs.lacking.in(presence, name,
    Check.At{way, S.put(name, values, Value.JObj{members})}) == Nil{}
    : List<&2, Value.Json>}

# by the cases of presence and values, with Bools.impossible and
# Cells.member_here
def not_lacking(presence, way, name, values, members, there):
  match presence values:
    case S.Optional{} Nil{}:
      {==}
    case S.Omittable{} Nil{}:
      {==}
    case S.Omittable{} Con{_, _}:
      {==}
    case S.Needed{} Nil{}:
      Empty.absurd({Defs.lacking.in(S.Needed{}, name,
        Check.At{way, Value.JObj{members}}) == Nil{} : List<&2, Value.Json>},
        Bools.impossible(there))
    case S.Or{_} Nil{}:
      {==}
    case S.Optional{} Con{_, _}:
      {==}
    case S.Needed{} Con{+value, _}:
      Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
        xx => Check.lacking(S.Needed{}, Json.str(name) <> way, xx,
          Value.JObj{Value.JPair{name, value, members}}),
        Cells.lookup(Value.JPair{name, value, members}, name), Some{value},
        Cells.member_here(name, value, members))
    case S.Or{_} Con{_, _}:
      {==}

# --- the other fields ---

# whether there is nothing in a list
def none(values: List<&2, Value.Json>) -> Bool:  # noqa: L001 only proofs read it
  match values:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# what is lacking in one object is in another with the same member
law lacking_same:
  for +presence: S.Presence
  for +way: List<&2, Value.Json>
  for +isobj: Bool
  for +got: Maybe<&2, Value.Json>
  for +one: Value.Json
  for +two: Value.Json
  for +hh: {Bool.pick(List<&2, Value.Json>, isobj,
    Check.lacking(presence, way, got, one), Nil{}) == Nil{}
    : List<&2, Value.Json>}
  {Bool.pick(List<&2, Value.Json>, isobj, Check.lacking(presence, way, got,
    two),
    Nil{}) == Nil{} : List<&2, Value.Json>}

# by the cases of presence, isobj and got, with Bools.impossible
def lacking_same(presence, way, isobj, got, one, two, hh):
  match presence isobj got:
    case _ False{} _:
      {==}
    case S.Optional{} True{} None{}:
      {==}
    case S.Optional{} True{} Some{_}:
      {==}
    case S.Omittable{} True{} None{}:
      {==}
    case S.Omittable{} True{} Some{_}:
      {==}
    case S.Or{_} True{} None{}:
      {==}
    case S.Or{_} True{} Some{_}:
      {==}
    case S.Needed{} True{} Some{_}:
      {==}
    case S.Needed{} True{} None{}:
      Empty.absurd({[Check.missing(way, two)] == Nil{} : List<&2, Value.Json>},
        Bools.impossible(Equal.cong(List<&2, Value.Json>, Bool, xx => none(xx),
          [Check.missing(way, one)], Nil{}, hh)))

# what is lacking is told by whether it is an object and by the member
law lacking_both:
  for +presence: S.Presence
  for +way: List<&2, Value.Json>
  for +new: Bool
  for +old: Bool
  for +got: Maybe<&2, Value.Json>
  for +had: Maybe<&2, Value.Json>
  for +input: Value.Json
  for +e1: {new == old : Bool}
  for +e2: {got == had : Maybe<&2, Value.Json>}
  {Bool.pick(List<&2, Value.Json>, new, Check.lacking(presence, way, got,
    input), Nil{}) == Bool.pick(List<&2, Value.Json>, old,
    Check.lacking(presence, way, had, input), Nil{}) : List<&2, Value.Json>}

# by rewriting one side into the other
def lacking_both(presence, way, new, old, got, had, input, e1, e2):
  %e1 : {Bool.pick(List<&2, Value.Json>, new, Check.lacking(presence, way, got,
    input), Nil{}) == Bool.pick(List<&2, Value.Json>, _,
    Check.lacking(presence, way, had, input), Nil{}) : List<&2, Value.Json>}
  %e2 : {Bool.pick(List<&2, Value.Json>, new, Check.lacking(presence, way, got,
    input), Nil{}) == Bool.pick(List<&2, Value.Json>, new,
    Check.lacking(presence, way, _, input), Nil{}) : List<&2, Value.Json>}
  {==}

# what the same JSON says is the same
law reads_at:
  for +shape: S.Shape
  for +values: List<&2, S.Of(shape)>
  for +old: List<&2, Check.At>
  for +new: List<&2, Check.At>
  for +same: {old == new : List<&2, Check.At>}
  for hold: Reads.Reads(shape, values, old)
  Reads.Reads(shape, values, new)

# by rewriting one side into the other
def reads_at(shape, values, _old, _new, same, hold):
  %same : Reads.Reads(shape, values, _)
  hold

# what is no record is told of, whatever it is
law record_same:
  for +isobj: Bool
  for +one: Check.At
  for +two: Check.At
  for +hh: {Check.none.if(isobj, _u => Check.no.record(one))
    == Nil{} : List<&2, Value.Json>}
  {Check.none.if(isobj, _u => Check.no.record(two)) == Nil{}
    : List<&2, Value.Json>}

# by the cases of isobj and one, with Bools.impossible
def record_same(isobj, one, two, hh):
  match isobj one:
    case True{} _:
      {==}
    case False{} Check.At{_, _}:
      Empty.absurd({Check.no.record(two) == Nil{} : List<&2, Value.Json>},
        Bools.impossible(Equal.cong(List<&2, Value.Json>, Bool, xx => none(xx),
          Check.no.record(one), Nil{}, hh)))

# --- no name twice in what is written ---

# a member of another name in front leaves what is told of this one
law put_repeated:
  for +way: List<&2, Value.Json>
  for +name: String
  for +values: List<&2, Value.Json>
  for +obj: Value.Json
  for +label: String
  for +differ: {String.eq(name, label) == False{} : Bool}
  {Check.repeated(way, S.put(name, values, obj), label)
    == Check.repeated(way, obj, label) : List<&2, Value.Json>}

# by the cases of values and obj
def put_repeated(way, name, values, obj, label, differ):
  match values obj:
    case Con{+value, _} Value.JObj{+members}:
      +miss = {Equal.trans(Bool, Value.find.eq(name, label),
        String.eq(name, label), False{}, Text.find_as_text(name, label), differ)
        : {Value.find.eq(name, label) == False{} : Bool}}
      %Equal.sym(Bool, Value.find.eq(name, label), False{}, miss) :
        {Check.twice(way, Check.second.on(_, members, label,
            _u => Check.second(members, label)))
          == Check.twice(way, Check.second(members, label))
          : List<&2, Value.Json>}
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
    case Nil{} _:
      {==}

# a member put before members that have none of its name is there once
law put_once:
  for +way: List<&2, Value.Json>
  for +name: String
  for +values: List<&2, Value.Json>
  for +members: Value.Json
  for +past: {Cells.lookup(members, name) == None{} : Maybe<&2, Value.Json>}
  {Check.repeated(way, S.put(name, values, Value.JObj{members}), name) == Nil{}
    : List<&2, Value.Json>}

# past the member put, or with none put, by Turns.silent_second
def put_once(way, name, values, members, past):
  match values:
    case Nil{}:
      Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
        x => Check.twice(way, x), Check.second(members, name), None{},
        Turns.silent_second(members, name, past))
    case Con{+value, _}:
      +same = {Equal.trans(Bool, Value.find.eq(name, name),
        String.eq(name, name), True{}, Text.find_as_text(name, name),
        Text.text_same(name)) : {Value.find.eq(name, name) == True{} : Bool}}
      %Equal.sym(Bool, Value.find.eq(name, name), True{}, same) :
        {Check.twice(way, Check.second.on(_, members, name,
            _u => Check.second(members, name))) == Nil{}
          : List<&2, Value.Json>}
      Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
        x => Check.twice(way, x), Check.member.in(members, name), None{}, past)

# the record that the other fields are has its own when there is one more
law aside:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +way: List<&2, Value.Json>
  for +name: String
  for +values: List<&2, Value.Json>
  for +obj: Value.Json
  for +record: {Declared.is_record(shape) == True{} : Bool}
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +alone: {Declared.has(name, Declared.names(shape)) == False{} : Bool}
  for hold: Reads.Reads(shape, [value], [Check.At{way, obj}])
  Reads.Reads(shape, [value], [Check.At{way, S.put(name, values, obj)}])

# by induction on shape and value
def aside(shape, value, way, name, values, obj, record, proper, alone, hold):
  match shape value:
    case S.Str{} +value:
      Empty.absurd(Reads.Reads(S.Str{}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.One{+names} +value:
      Empty.absurd(Reads.Reads(S.One{names}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Formed{+form} +value:
      Empty.absurd(Reads.Reads(S.Formed{form}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Whole{+low, +high} +value:
      Empty.absurd(Reads.Reads(S.Whole{low, high}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Signed{+low, +high} +value:
      Empty.absurd(Reads.Reads(S.Signed{low, high}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Dec{} +value:
      Empty.absurd(Reads.Reads(S.Dec{}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Flag{} +value:
      Empty.absurd(Reads.Reads(S.Flag{}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Many{+of} +value:
      Empty.absurd(Reads.Reads(S.Many{of}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Opt{+of} +value:
      Empty.absurd(Reads.Reads(S.Opt{of}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Named{+label, +of} +value:
      Empty.absurd(Reads.Reads(S.Named{label, of}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Strict{+of} +value:
      Empty.absurd(Reads.Reads(S.Strict{of}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Dict{+of} +value:
      Empty.absurd(Reads.Reads(S.Dict{of}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Obj{} +value:
      Empty.absurd(Reads.Reads(S.Obj{}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.Any{} +value:
      Empty.absurd(Reads.Reads(S.Any{}, [value],
        [Check.At{way, S.put(name, values, obj)}]), Bools.impossible(record))
    case S.End{} _:
      (one, _none) = hold
      (Equal.trans(List<&2, Value.Json>,
        Check.not.record(Check.At{way, S.put(name, values, obj)}),
        Check.none.if(Json.is_obj(obj),
          _u => Check.no.record(Check.At{way, S.put(name, values, obj)})),
        Nil{},
        Equal.cong(Bool, List<&2, Value.Json>,
          xx => Check.none.if(xx,
            _u => Check.no.record(Check.At{way, S.put(name, values, obj)})),
          Json.is_obj(S.put(name, values, obj)), Json.is_obj(obj),
          Writes.put_obj(name, values, obj)),
        record_same(Json.is_obj(obj), Check.At{way, obj},
          Check.At{way, S.put(name, values, obj)}, one)), Unit{})
    case S.Row{+label, +says, +presence, +of, +rest} Tuple{+value, +others}:
      (none, two) = hold
      (clean, bare) = none
      (one, three) = two
      (left, _none) = three
      +new = {S.put(name, values, obj) : Value.Json}
      +same = Writes.put_past(name, values, obj, label,
        Bools.neither_left(String.eq(name, label),
          Declared.has(name, Declared.names(rest)), alone))
      ((Equal.trans(List<&2, Value.Json>,
        Defs.repeated.in(label, Check.At{way, new}),
        Defs.repeated.in(label, Check.At{way, obj}), Nil{},
        put_repeated(Json.str(label) <> way, name, values, obj, label,
          Bools.neither_left(String.eq(name, label),
            Declared.has(name, Declared.names(rest)), alone)), clean),
      Equal.trans(List<&2, Value.Json>,
        Defs.lacking.in(presence, label, Check.At{way, new}),
        Bool.pick(List<&2, Value.Json>, Json.is_obj(obj),
          Check.lacking(presence, Json.str(label) <> way,
            Check.member(obj, label), new), Nil{}), Nil{},
        lacking_both(presence, Json.str(label) <> way, Json.is_obj(new),
          Json.is_obj(obj), Check.member(new, label), Check.member(obj, label),
          new, Writes.put_obj(name, values, obj), same),
        lacking_same(presence, Json.str(label) <> way, Json.is_obj(obj),
          Check.member(obj, label), obj, new, bare))),
        reads_at(of, S.held(presence, S.Of(of), value),
          Check.given(S.sent(presence, of), Json.str(label) <> way,
            Check.member(obj, label)),
          Check.given(S.sent(presence, of), Json.str(label) <> way,
            Check.member(new, label)),
          Equal.cong(Maybe<&2, Value.Json>, List<&2, Check.At>,
            xx => Check.given(S.sent(presence, of), Json.str(label) <> way, xx),
            Check.member(obj, label), Check.member(new, label),
            Equal.sym(Maybe<&2, Value.Json>, Check.member(new, label),
              Check.member(obj, label), same)), one),
        aside(rest, others, way, name, values, obj,
          Rows.record(label, of, rest, proper),
          Rows.proper(label, of, rest, proper),
          Bools.neither_right(String.eq(name, label),
            Declared.has(name, Declared.names(rest)), alone), left), Unit{})

# --- every value ---

# nothing says nothing
law reads_nothing:
  for +shape: S.Shape
  Reads.Reads(shape, Nil{}, Nil{})

# by the cases of shape
def reads_nothing(shape):
  match shape:
    case S.Str{}:
      Unit{}
    case S.One{_}:
      Unit{}
    case S.Formed{_}:
      Unit{}
    case S.Whole{_, _}:
      Unit{}
    case S.Signed{_, _}:
      Unit{}
    case S.Dec{}:
      Unit{}
    case S.Flag{}:
      Unit{}
    case S.Many{_}:
      Unit{}
    case S.Opt{_}:
      Unit{}
    case S.Named{_, _}:
      Unit{}
    case S.Strict{_}:
      Unit{}
    case S.Dict{_}:
      Unit{}
    case S.Obj{}:
      Unit{}
    case S.Any{}:
      Unit{}
    case S.End{}:
      Unit{}
    case S.Row{_, _, _, _, _}:
      Unit{}

# something is written of values
law write_more:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +more: List<&2, S.Of(shape)>
  {none(S.write(shape, value <> more)) == False{} : Bool}

# by the cases of shape and value
def write_more(shape, value, more):
  match shape value:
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
    case S.Dec{} S.Decimal{_}:
      {==}
    case S.Flag{} _:
      {==}
    case S.Many{_} _:
      {==}
    case S.Opt{_} _:
      {==}
    case S.Named{_, _} _:
      {==}
    case S.Strict{_} _:
      {==}
    case S.Dict{_} _:
      {==}
    case S.Obj{} _:
      {==}
    case S.Any{} _:
      {==}
    case S.End{} _:
      {==}
    case S.Row{_, _, _, _, _} Tuple{_, _}:
      {==}

# the first of a list, or null
law first_same:
  for +one: Value.Json
  for +two: Value.Json
  for +more: List<&2, Value.Json>
  for +others: List<&2, Value.Json>
  for +same: {one <> more == two <> others : List<&2, Value.Json>}
  {one == two : Value.Json}

# by rewriting one side into the other
def first_same(one, two, more, others, same):
  Equal.cong(List<&2, Value.Json>, Value.Json, xx => S.head(xx), one <> more,
    two <> others, same)

# all but the first of a list
def rest(values: List<&2, Value.Json>) -> List<&2, Value.Json>:  # noqa: L001 only proofs read it
  match values:
    case Nil{}:
      Nil{}
    case Con{_, more}:
      more

# are the same when the lists are
law rest_same:
  for +one: Value.Json
  for +two: Value.Json
  for +more: List<&2, Value.Json>
  for +others: List<&2, Value.Json>
  for +same: {one <> more == two <> others : List<&2, Value.Json>}
  {more == others : List<&2, Value.Json>}

# by rewriting one side into the other
def rest_same(one, two, more, others, same):
  Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, xx => rest(xx),
    one <> more, two <> others, same)

# the first of two that are so
def one.of(-A: Type, -B: Type, pair: A & B) -> A:
  (one, _) = pair
  one

# and the second
def two.of(-A: Type, -B: Type, pair: A & B) -> B:
  (_, two) = pair
  two

# the names of these members, and the values they say
def Written(  # noqa: L001 only proofs read it
  zipped: List<&2, Value.Member()>,
  way: List<&2, Value.Json>,
  names: List<&2, String>,
  later: List<&2, Value.Json>
) -> Type:
  {S.keys(Value.Json, zipped) == names : List<&2, String>}
    & {values.of(Check.entries(zipped, way)) == later : List<&2, Value.Json>}

# one more member
def written_named.more(
  +name: String,
  +first: Value.Json,
  +names: List<&2, String>,
  +later: List<&2, Value.Json>,
  +way: List<&2, Value.Json>,
  +zipped: List<&2, Value.Member()>,
  got: Written(zipped, way, names, later)
) -> {name <> S.keys(Value.Json, zipped) == name <> names : List<&2, String>}
  & {first <> values.of(Check.entries(zipped, way)) == first <> later : List<&2, Value.Json>}:
  (keys, said) = got
  (Equal.cong(List<&2, String>, List<&2, String>, xs => name <> xs, S.keys(Value.Json, zipped), names, keys),
    Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, xs => first <> xs, values.of(Check.entries(zipped, way)),
      later, said))

# what is written of a map's value has its names, and says its values
def written_named(
  +of: S.Shape,
  value: List<&2, S.Named.value(S.Of(of))>,
  +way: List<&2, Value.Json>
) -> {S.keys(Value.Json, S.zip(Value.Json, S.keys(S.Of(of), value), S.write(of, S.items(S.Of(of), value))))
    == S.keys(S.Of(of), value) : List<&2, String>}
  & {values.of(Check.entries(S.zip(Value.Json, S.keys(S.Of(of), value), S.write(of, S.items(S.Of(of), value))), way))
    == S.write(of, S.items(S.Of(of), value)) : List<&2, Value.Json>}:
  match value:
    case Nil{}:
      %Equal.sym(List<&2, Value.Json>, S.write(of, []), [], Writes.write_none(of)) :
        {S.keys(Value.Json, S.zip(Value.Json, [], _)) == [] : List<&2, String>}
          & {values.of(Check.entries(S.zip(Value.Json, [], _), way)) == _ : List<&2, Value.Json>}
      ({==}, {==})
    case Con{Tuple{+name, +one}, +more}:
      +names = {S.keys(S.Of(of), more) : List<&2, String>}
      +items = {S.items(S.Of(of), more) : List<&2, S.Of(of)>}
      +later = {S.write(of, items) : List<&2, Value.Json>}
      +first = {S.json(of, one) : Value.Json}
      %Equal.sym(List<&2, Value.Json>, S.write(of, one <> items), first <> later, Writes.write_cons(of, one, items)) :
        {S.keys(Value.Json, S.zip(Value.Json, name <> names, _)) == name <> names : List<&2, String>}
          & {values.of(Check.entries(S.zip(Value.Json, name <> names, _), way)) == _ : List<&2, Value.Json>}
      written_named.more(name, first, names, later, way, S.zip(Value.Json, names, later), written_named(of, more, way))

# the JSON that was written of values says them, wherever it is
law written:
  for +shape: S.Shape
  for +values: List<&2, S.Of(shape)>
  for +ats: List<&2, Check.At>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +fit: {Values.fit(shape, values) == True{} : Bool}
  for +plain: {Values.plain(shape, values) == True{} : Bool}
  for +same: {values.of(ats) == S.write(shape, values) : List<&2, Value.Json>}
  Reads.Reads(shape, values, ats)

# by induction on shape, values and ats
def written(shape, values, ats, proper, fit, plain, same):
  match shape values ats:
    case shape Nil{} Nil{}:
      reads_nothing(shape)
    case shape Nil{} Con{Check.At{+way, +json}, +ats}:
      Empty.absurd(Reads.Reads(shape, Nil{}, Check.At{way, json} <> ats),
        Bools.impossible(Equal.cong(List<&2, Value.Json>, Bool, xx => none(xx),
          json <> values.of(ats), Nil{},
          Equal.trans(List<&2, Value.Json>, json <> values.of(ats),
            S.write(shape, Nil{}), Nil{}, same, Writes.write_none(shape)))))
    case shape Con{+value, +more} Nil{}:
      Empty.absurd(Reads.Reads(shape, value <> more, Nil{}),
        Bools.absurd(Equal.trans(Bool, True{},
          none(S.write(shape, value <> more)), False{},
          Equal.cong(List<&2, Value.Json>, Bool, xx => none(xx), Nil{},
            S.write(shape, value <> more), same),
          write_more(shape, value, more))))
    case S.Str{} Con{+value, +more} Con{Check.At{+way, +json}, +ats}:
      +this = first_same(json, Json.str(value), values.of(ats),
        S.write(S.Str{}, more), same)
      +that = rest_same(json, Json.str(value), values.of(ats),
        S.write(S.Str{}, more), same)
      (Equal.trans(Check.Read<String>, Check.text(Check.At{way, json}),
        Check.text(Check.At{way, Json.str(value)}),
          Check.Good{value}, Equal.cong(Value.Json, Check.Read<String>,
            xx => Check.text(Check.At{way, xx}), json, Json.str(value), this),
        {==}),
        written(S.Str{}, more, ats, proper, fit, plain, that))
    case S.One{+names} Con{+value, +more} Con{Check.At{+way, +json}, +ats}:
      +this = first_same(json, Json.str(value), values.of(ats),
        S.write(S.One{names}, more), same)
      +that = rest_same(json, Json.str(value), values.of(ats),
        S.write(S.One{names}, more), same)
      (Equal.trans(Check.Read<String>, Check.one(names, Check.At{way, json}),
        Check.one(names, Check.At{way, Json.str(value)}),
          Check.Good{value}, Equal.cong(Value.Json, Check.Read<String>,
            xx => Check.one(names, Check.At{way, xx}), json, Json.str(value),
              this),
        Leaves.one_good(names, value, way,
          Bools.left(List.contains(~String, ~String.eq, names, value),
          Values.fit(S.One{names}, more), fit))),
        written(S.One{names}, more, ats, proper,
          Bools.right(List.contains(~String, ~String.eq, names, value),
          Values.fit(S.One{names}, more), fit), plain, that))
    case S.Formed{+form} Con{+value, +more} Con{Check.At{+way, +json}, +ats}:
      +this = first_same(json, Json.str(value), values.of(ats),
        S.write(S.Formed{form}, more), same)
      +that = rest_same(json, Json.str(value), values.of(ats),
        S.write(S.Formed{form}, more), same)
      (Equal.trans(Check.Read<String>, Check.formed(form, Check.At{way, json}),
        Check.formed(form, Check.At{way, Json.str(value)}),
          Check.Good{value}, Equal.cong(Value.Json, Check.Read<String>,
            xx => Check.formed(form, Check.At{way, xx}), json, Json.str(value),
              this),
        Leaves.formed_good(form, value, Check.At{way, Json.str(value)},
          Bools.left(Form.holds(form, value),
          Values.fit(S.Formed{form}, more), fit))),
        written(S.Formed{form}, more, ats, proper,
          Bools.right(Form.holds(form, value),
          Values.fit(S.Formed{form}, more), fit), plain, that))
    case S.Whole{+low, +high} Con{+value, +more} Con{Check.At{+way, +json},
      +ats}:
      +this = first_same(json, Json.num(N.digits(value)), values.of(ats),
        S.write(S.Whole{low, high}, more), same)
      +that = rest_same(json, Json.num(N.digits(value)), values.of(ats),
        S.write(S.Whole{low, high}, more), same)
      (Equal.trans(Check.Read<U32>, Check.whole(low, high, Check.At{way, json}),
        Check.whole(low, high, Check.At{way, Json.num(N.digits(value))}),
          Check.Good{value}, Equal.cong(Value.Json, Check.Read<U32>,
            xx => Check.whole(low, high, Check.At{way, xx}), json,
              Json.num(N.digits(value)), this),
        Leaves.whole_good(low, high, value, way,
          Bools.left(Bool.and(Bool.not(U32.is_lt(value, low)),
          Values.under(value, high)),
          Values.fit(S.Whole{low, high}, more), fit))),
        written(S.Whole{low, high}, more, ats, proper,
          Bools.right(Bool.and(Bool.not(U32.is_lt(value, low)),
          Values.under(value, high)),
          Values.fit(S.Whole{low, high}, more), fit), plain, that))
    case S.Signed{+low, +high} Con{+value, +more} Con{Check.At{+way, +json},
      +ats}:
      +this = first_same(json, Json.num(N.show(value)), values.of(ats),
        S.write(S.Signed{low, high}, more), same)
      +that = rest_same(json, Json.num(N.show(value)), values.of(ats),
        S.write(S.Signed{low, high}, more), same)
      (Equal.trans(Check.Read<N.Int>, Check.signed(low, high, Check.At{way,
        json}), Check.signed(low, high, Check.At{way, Json.num(N.show(value))}),
          Check.Good{value}, Equal.cong(Value.Json, Check.Read<N.Int>,
            xx => Check.signed(low, high, Check.At{way, xx}), json,
              Json.num(N.show(value)), this),
        Leaves.signed_good(low, high, value, way,
          Bools.left(Bool.and(Values.int.over(value, low),
          Values.int.under(value, high)),
          Values.fit(S.Signed{low, high}, more), fit),
          Bools.left(Values.one_zero(value), Values.plain(S.Signed{low, high},
            more), plain))),
        written(S.Signed{low, high}, more, ats, proper,
          Bools.right(Bool.and(Values.int.over(value, low),
          Values.int.under(value, high)),
          Values.fit(S.Signed{low, high}, more), fit),
            Bools.right(Values.one_zero(value),
          Values.plain(S.Signed{low, high}, more), plain), that))
    case S.Dec{} Con{S.Decimal{+digits}, +more} Con{Check.At{+way, +json},
      +ats}:
      +this = first_same(json, Json.num(digits), values.of(ats),
        S.write(S.Dec{}, more), same)
      +that = rest_same(json, Json.num(digits), values.of(ats),
        S.write(S.Dec{}, more), same)
      (Equal.trans(Check.Read<S.Decimal>, Check.decimal(Check.At{way, json}),
        Check.decimal(Check.At{way, Json.num(digits)}),
          Check.Good{S.Decimal{digits}}, Equal.cong(Value.Json,
            Check.Read<S.Decimal>,
            xx => Check.decimal(Check.At{way, xx}), json, Json.num(digits),
              this),
        Leaves.decimal_good(digits, way, Bools.left(Value.num.ok(digits),
          Values.fit(S.Dec{}, more), fit))),
        written(S.Dec{}, more, ats, proper, Bools.right(Value.num.ok(digits),
          Values.fit(S.Dec{}, more), fit), plain, that))
    case S.Flag{} Con{+value, +more} Con{Check.At{+way, +json}, +ats}:
      +this = first_same(json, Json.bool(value), values.of(ats),
        S.write(S.Flag{}, more), same)
      +that = rest_same(json, Json.bool(value), values.of(ats),
        S.write(S.Flag{}, more), same)
      (Equal.trans(Check.Read<Bool>, Check.flag(Check.At{way, json}),
        Check.flag(Check.At{way, Json.bool(value)}),
          Check.Good{value}, Equal.cong(Value.Json, Check.Read<Bool>,
            xx => Check.flag(Check.At{way, xx}), json, Json.bool(value), this),
        {==}),
        written(S.Flag{}, more, ats, proper, fit, plain, that))
    case S.Obj{} Con{+value, +more} Con{Check.At{+way, +json}, +ats}:
      +this = first_same(json, value, values.of(ats),
        S.write(S.Obj{}, more), same)
      +that = rest_same(json, value, values.of(ats),
        S.write(S.Obj{}, more), same)
      (Equal.trans(Check.Read<Value.Json>, Check.object(Check.At{way, json}),
        Check.object(Check.At{way, value}),
          Check.Good{value}, Equal.cong(Value.Json, Check.Read<Value.Json>,
            xx => Check.object(Check.At{way, xx}), json, value, this),
        Leaves.object_good(value, way, Bools.left(Json.is_obj(value),
          Values.fit(S.Obj{}, more), fit))),
        written(S.Obj{}, more, ats, proper, Bools.right(Json.is_obj(value),
          Values.fit(S.Obj{}, more), fit), plain, that))
    case S.Any{} Con{+value, +more} Con{Check.At{+way, +json}, +ats}:
      (first_same(json, value, values.of(ats), S.write(S.Any{}, more), same),
        written(S.Any{}, more, ats, proper, fit, plain,
          rest_same(json, value, values.of(ats), S.write(S.Any{}, more), same)))
    case S.Many{+of} Con{+value, +more} Con{Check.At{+way, +json}, +ats}:
      +js = {S.write(of, value) : List<&2, Value.Json>}
      +this = first_same(json, Json.arr(js), values.of(ats),
        S.write(S.Many{of}, more), same)
      +that = rest_same(json, Json.arr(js), values.of(ats),
        S.write(S.Many{of}, more), same)
      %Equal.sym(Value.Json, json, Json.arr(js), this) :
        {Check.not.list(Check.At{way, _}) == Nil{} : List<&2, Value.Json>}
          & Reads.Reads(of, value, Check.items(Check.At{way, _}))
          & Reads.Reads(S.Many{of}, more, ats)
      ({==}, written(of, value, Check.items(Check.At{way, Json.arr(js)}),
        proper,
          Bools.left(Values.fit(of, value), Values.fit(S.Many{of}, more), fit),
          Bools.left(Values.plain(of, value), Values.plain(S.Many{of}, more),
            plain), items_same(js, way)),
        written(S.Many{of}, more, ats, proper,
          Bools.right(Values.fit(of, value), Values.fit(S.Many{of}, more), fit),
          Bools.right(Values.plain(of, value), Values.plain(S.Many{of}, more),
            plain), that))
    case S.Opt{+of} Con{+value, +more} Con{Check.At{+way, +json}, +ats}:
      +some = {S.some(S.Of(of), value) : List<&2, S.Of(of)>}
      +js = {S.write(of, some) : List<&2, Value.Json>}
      +this = first_same(json, S.head(js), values.of(ats),
        S.write(S.Opt{of}, more), same)
      +that = rest_same(json, S.head(js), values.of(ats),
        S.write(S.Opt{of}, more), same)
      +clear = Bools.left(Bool.and(Values.told(js), Values.plain(of, some)),
        Values.plain(S.Opt{of}, more), plain)
      %Equal.sym(Value.Json, json, S.head(js), this) :
        Reads.Reads(of, some, Check.unless.null(Check.At{way, _}))
          & Reads.Reads(S.Opt{of}, more, ats)
      (written(of, some, Check.unless.null(Check.At{way, S.head(js)}), proper,
          Bools.left(Values.fit(of, some), Values.fit(S.Opt{of}, more), fit),
          Bools.right(Values.told(js), Values.plain(of, some), clear),
          perhaps_same(js, way, Writes.short_some(of, value),
            Bools.left(Values.told(js), Values.plain(of, some), clear))),
        written(S.Opt{of}, more, ats, proper,
          Bools.right(Values.fit(of, some), Values.fit(S.Opt{of}, more), fit),
          Bools.right(Bool.and(Values.told(js), Values.plain(of, some)),
            Values.plain(S.Opt{of}, more), plain), that))
    case S.Named{+name, +of} Con{+value, +more} Con{Check.At{+way, +json},
      +ats}:
      +this = first_same(json, S.json(of, value), values.of(ats),
        S.write(S.Named{name, of}, more), same)
      (written(of, [value], [Check.At{way, json}], proper,
          Bools.left(Values.fit(of, [value]),
            Values.fit(S.Named{name, of}, more), fit),
          Bools.left(Values.plain(of, [value]),
            Values.plain(S.Named{name, of}, more), plain),
          Equal.trans(List<&2, Value.Json>, [json], [S.json(of, value)],
            S.write(of, [value]),
            Equal.cong(Value.Json, List<&2, Value.Json>, xx => [xx], json,
              S.json(of, value), this),
            Equal.sym(List<&2, Value.Json>, S.write(of, [value]),
              [S.json(of, value)], Writes.write_one(of, value)))),
        written(S.Named{name, of}, more, ats, proper,
          Bools.right(Values.fit(of, [value]),
            Values.fit(S.Named{name, of}, more), fit),
          Bools.right(Values.plain(of, [value]),
            Values.plain(S.Named{name, of}, more), plain),
          rest_same(json, S.json(of, value), values.of(ats),
            S.write(S.Named{name, of}, more), same)))
    case S.Strict{+of} Con{+value, +more} Con{Check.At{+way, +json},
      +ats}:
      +this = first_same(json, S.json(of, value), values.of(ats),
        S.write(S.Strict{of}, more), same)
      +record = Bools.left(Declared.is_record(of), Declared.proper(of), proper)
      +sound = Bools.right(Declared.is_record(of), Declared.proper(of), proper)
      (Equal.trans(Bool, Check.known(json, Declared.names(of)),
          Check.known(S.json(of, value), Declared.names(of)), True{},
          Equal.cong(Value.Json, Bool, xx => Check.known(xx, Declared.names(of)), json,
            S.json(of, value), this),
          Strict.writes_known(of, value, record, sound)),
        written(of, [value], [Check.At{way, json}], sound,
          Bools.left(Values.fit(of, [value]),
            Values.fit(S.Strict{of}, more), fit),
          Bools.left(Values.plain(of, [value]),
            Values.plain(S.Strict{of}, more), plain),
          Equal.trans(List<&2, Value.Json>, [json], [S.json(of, value)],
            S.write(of, [value]),
            Equal.cong(Value.Json, List<&2, Value.Json>, xx => [xx], json,
              S.json(of, value), this),
            Equal.sym(List<&2, Value.Json>, S.write(of, [value]),
              [S.json(of, value)], Writes.write_one(of, value)))),
        written(S.Strict{of}, more, ats, proper,
          Bools.right(Values.fit(of, [value]),
            Values.fit(S.Strict{of}, more), fit),
          Bools.right(Values.plain(of, [value]),
            Values.plain(S.Strict{of}, more), plain),
          rest_same(json, S.json(of, value), values.of(ats),
            S.write(S.Strict{of}, more), same)))
    case S.Dict{+of} Con{+value, +more} Con{Check.At{+way, +json}, +ats}:
      +names = {S.keys(S.Of(of), value) : List<&2, String>}
      +items = {S.items(S.Of(of), value) : List<&2, S.Of(of)>}
      +js = {S.write(of, items) : List<&2, Value.Json>}
      +obj = {Value.JObj{S.paired(names, js)} : Value.Json}
      +this = first_same(json, obj, values.of(ats), S.write(S.Dict{of}, more), same)
      +that = rest_same(json, obj, values.of(ats), S.write(S.Dict{of}, more), same)
      +head = Bools.left(Bool.and(Declared.distinct(names), Values.fit(of, items)), Values.fit(S.Dict{of}, more), fit)
      +once = Bools.left(Declared.distinct(names), Values.fit(of, items), head)
      +zipped = {S.zip(Value.Json, names, js) : List<&2, Value.Member()>}
      +keys = one.of({S.keys(Value.Json, zipped) == names : List<&2, String>},
        {values.of(Check.entries(zipped, way)) == js : List<&2, Value.Json>}, written_named(of, value, way))
      +said = two.of({S.keys(Value.Json, zipped) == names : List<&2, String>},
        {values.of(Check.entries(zipped, way)) == js : List<&2, Value.Json>}, written_named(of, value, way))
      %Equal.sym(Value.Json, json, obj, this) :
        Reads.Reads(S.Dict{of}, value <> more, Check.At{way, _} <> ats)
      %Equal.sym(List<&2, Value.Member()>, Json.members(obj), zipped, Map.paired_members(names, js)) :
        (({Check.not.map(Check.At{way, obj}) == Nil{} : List<&2, Value.Json>}
          & {S.keys(Value.Json, _) == names : List<&2, String>})
          & {Check.doubled(Dict.twice(_), way) == Nil{} : List<&2, Value.Json>})
          & Reads.Reads(of, items, Check.entries(_, way))
          & Reads.Reads(S.Dict{of}, more, ats)
      ((({==}, keys), Map.silent(zipped, way, Equal.trans(Bool, Declared.distinct(S.keys(Value.Json, zipped)),
          Declared.distinct(names), True{},
          Equal.cong(List<&2, String>, Bool, xs => Declared.distinct(xs), S.keys(Value.Json, zipped), names, keys),
          once))),
        (written(of, items, Check.entries(zipped, way), proper,
            Bools.right(Declared.distinct(names), Values.fit(of, items), head),
            Bools.left(Values.plain(of, items), Values.plain(S.Dict{of}, more), plain), said),
          written(S.Dict{of}, more, ats, proper,
            Bools.right(Bool.and(Declared.distinct(names), Values.fit(of, items)), Values.fit(S.Dict{of}, more), fit),
            Bools.right(Values.plain(of, items), Values.plain(S.Dict{of}, more), plain), that)))
    case S.End{} Con{_, +more} Con{Check.At{+way, +json}, +ats}:
      (Equal.cong(Value.Json, List<&2, Value.Json>,
          xx => Check.not.record(Check.At{way, xx}), json, Json.obj(Nil{}),
          first_same(json, Json.obj(Nil{}), values.of(ats),
            S.write(S.End{}, more), same)),
        written(S.End{}, more, ats, proper, fit, plain,
          rest_same(json, Json.obj(Nil{}), values.of(ats),
            S.write(S.End{}, more), same)))
    case S.Row{+name, +says, +presence, +of, +rest}
      Con{Tuple{+value, +others}, +more} Con{Check.At{+way, +json}, +ats}:
      +held = {S.held(presence, S.Of(of), value) : List<&2, S.Of(of)>}
      +js = {S.write(of, held) : List<&2, Value.Json>}
      +row = {S.Row{name, says, presence, of, rest} : S.Shape}
      +record = Rows.record(name, of, rest, proper)
      +sound = Rows.proper(name, of, rest, proper)
      +members = {inside(S.json(rest, others)) : Value.Json}
      +whole = is_inside(S.json(rest, others),
        Writes.record_obj(rest, others, record, sound))
      +fits = Bools.left(Bool.and(Values.fit(of, held),
        Values.fit(rest, [others])), Values.fit(row, more), fit)
      +plains = Bools.left(Bool.and(Bool.and(Values.told.in(presence, of, js),
        Values.plain(of, held)), Values.plain(rest, [others])),
        Values.plain(row, more), plain)
      +first = Bools.left(Bool.and(Values.told.in(presence, of, js),
        Values.plain(of, held)), Values.plain(rest, [others]), plains)
      +there = Writes.held_there(of, presence, value)
      +this = Equal.trans(Value.Json, json,
        S.put(name, js, S.json(rest, others)),
        S.put(name, js, Value.JObj{members}),
        first_same(json, S.put(name, js, S.json(rest, others)), values.of(ats),
          S.write(row, more), same),
        Equal.cong(Value.Json, Value.Json, xx => S.put(name, js, xx),
          S.json(rest, others), Value.JObj{members},
          Equal.sym(Value.Json, Value.JObj{members}, S.json(rest, others),
            whole)))
      +past = Equal.trans(Maybe<&2, Value.Json>, Cells.lookup(members, name),
        Check.member(S.json(rest, others), name), None{},
        Equal.cong(Value.Json, Maybe<&2, Value.Json>,
          xx => Check.member(xx, name), Value.JObj{members},
          S.json(rest, others), whole),
        Writes.record_past(rest, others, name, record, sound,
          Rows.alone(name, of, rest, proper)))
      %Equal.sym(Value.Json, json, S.put(name, js, Value.JObj{members}), this) :
        ({Defs.repeated.in(name, Check.At{way, _}) == Nil{}
          : List<&2, Value.Json>}
          & {Defs.lacking.in(presence, name, Check.At{way, _}) == Nil{}
            : List<&2, Value.Json>})
          & Reads.Reads(of, held,
            Defs.given.in(S.sent(presence, of), name, Check.At{way, _}))
          & Reads.Reads(rest, [others], [Check.At{way, _}])
          & Reads.Reads(row, more, ats)
      ((put_once(Json.str(name) <> way, name, js, members, past),
        not_lacking(presence, way, name, js, members, there)),
        written(of, held,
          Defs.given.in(S.sent(presence, of), name,
            Check.At{way, S.put(name, js, Value.JObj{members})}),
          Rows.inside(name, of, rest, proper),
          Bools.left(Values.fit(of, held), Values.fit(rest, [others]), fits),
          Bools.right(Values.told.in(presence, of, js), Values.plain(of, held),
            first),
          given_same(presence, of, Json.str(name) <> way, name, js, members,
            Writes.short_held(of, presence, value),
            Bools.left(Values.told.in(presence, of, js), Values.plain(of, held),
              first), there, past)),
        aside(rest, others, way, name, js, Value.JObj{members}, record, sound,
          Rows.alone(name, of, rest, proper),
          written(rest, [others], [Check.At{way, Value.JObj{members}}], sound,
            Bools.right(Values.fit(of, held), Values.fit(rest, [others]), fits),
            Bools.right(Bool.and(Values.told.in(presence, of, js),
              Values.plain(of, held)), Values.plain(rest, [others]), plains),
            Equal.trans(List<&2, Value.Json>, [Value.JObj{members}],
              [S.json(rest, others)], S.write(rest, [others]),
              Equal.cong(Value.Json, List<&2, Value.Json>, xx => [xx],
                Value.JObj{members}, S.json(rest, others), whole),
              Equal.sym(List<&2, Value.Json>, S.write(rest, [others]),
                [S.json(rest, others)], Writes.write_one(rest, others))))),
        written(row, more, ats, proper,
          Bools.right(Bool.and(Values.fit(of, held),
            Values.fit(rest, [others])), Values.fit(row, more), fit),
          Bools.right(Bool.and(Bool.and(Values.told.in(presence, of, js),
            Values.plain(of, held)), Values.plain(rest, [others])),
            Values.plain(row, more), plain),
          rest_same(json, S.put(name, js, S.json(rest, others)),
            values.of(ats), S.write(row, more), same)))
