# What is written of a record, and what is found in it.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../shape.bend as S
import ../check.bend as Check
import ../declared.bend as Declared
import ./bools.bend as Bools
import ./cells.bend as Cells
import ./rows.bend as Rows
import ./text.bend as Text

# --- how many values are written ---

# nothing is written of nothing
law write_none:
  for +shape: S.Shape
  {S.write(shape, Nil{}) == Nil{} : List<&2, Value.Json>}

# by the cases of shape
def write_none(shape):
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

# one value is written as one
law write_one:
  for +shape: S.Shape
  for +value: S.Of(shape)
  {S.write(shape, [value]) == [S.json(shape, value)] : List<&2, Value.Json>}

# by the cases of shape and value
def write_one(shape, value):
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

# whether a list has at most one value
def short(values: List<&2, Value.Json>) -> Bool:  # noqa: L001 only proofs read it
  match values:
    case Con{_, Con{_, _}}:
      False{}
    case _:
      True{}

# a value there may be is written as one, or none
law short_some:
  for +shape: S.Shape
  for +value: Maybe<&2, S.Of(shape)>
  {short(S.write(shape, S.some(S.Of(shape), value))) == True{} : Bool}

# by the cases of value, with write_none and write_one
def short_some(shape, value):
  match value:
    case None{}:
      Equal.cong(List<&2, Value.Json>, Bool, xx => short(xx),
        S.write(shape, Nil{}), Nil{}, write_none(shape))
    case Some{+value}:
      Equal.cong(List<&2, Value.Json>, Bool, xx => short(xx),
        S.write(shape, [value]), [S.json(shape, value)],
        write_one(shape, value))

# so is a field's
law short_held:
  for +shape: S.Shape
  for +presence: S.Presence
  for +value: S.Held(presence, S.Of(shape))
  {short(S.write(shape, S.held(presence, S.Of(shape), value))) == True{}
    : Bool}

# by the cases of presence and value, with short_some and write_one
def short_held(shape, presence, value):
  match presence value:
    case S.Optional{} value:
      short_some(shape, value)
    case S.Omittable{} value:
      short_some(shape, value)
    case S.Needed{} +value:
      Equal.cong(List<&2, Value.Json>, Bool, xx => short(xx),
        S.write(shape, [value]), [S.json(shape, value)],
        write_one(shape, value))
    case S.Or{_} +value:
      Equal.cong(List<&2, Value.Json>, Bool, xx => short(xx),
        S.write(shape, [value]), [S.json(shape, value)],
        write_one(shape, value))

# whether there is a value for a field that has to have one
def there(presence: S.Presence, values: List<&2, Value.Json>) -> Bool:  # noqa: L001 only proofs read it
  match presence values:
    case S.Optional{} _:
      True{}
    case S.Omittable{} _:
      True{}
    case _ Nil{}:
      False{}
    case _ Con{_, _}:
      True{}

# one that may be missing has not
law there_may:
  for +values: List<&2, Value.Json>
  {there(S.Optional{}, values) == True{} : Bool}

# by the cases of values
def there_may(values):
  match values:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# nor has one that may be left out
law there_left:
  for +values: List<&2, Value.Json>
  {there(S.Omittable{}, values) == True{} : Bool}

# by the cases of values
def there_left(values):
  match values:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# there is, when it is written
law held_there:
  for +shape: S.Shape
  for +presence: S.Presence
  for +value: S.Held(presence, S.Of(shape))
  {there(presence, S.write(shape, S.held(presence, S.Of(shape), value)))
    == True{} : Bool}

# by the cases of presence and value, with there_may and write_one
def held_there(shape, presence, value):
  match presence value:
    case S.Optional{} value:
      there_may(S.write(shape, S.some(S.Of(shape), value)))
    case S.Omittable{} value:
      there_left(S.write(shape, S.some(S.Of(shape), value)))
    case S.Needed{} +value:
      Equal.cong(List<&2, Value.Json>, Bool, xx => there(S.Needed{}, xx),
        S.write(shape, [value]), [S.json(shape, value)],
        write_one(shape, value))
    case S.Or{+other} +value:
      Equal.cong(List<&2, Value.Json>, Bool, xx => there(S.Or{other}, xx),
        S.write(shape, [value]), [S.json(shape, value)],
        write_one(shape, value))

# --- an object with one more member ---

# is an object as it was
law put_obj:
  for +name: String
  for +values: List<&2, Value.Json>
  for +obj: Value.Json
  {Json.is_obj(S.put(name, values, obj)) == Json.is_obj(obj) : Bool}

# by the cases of values and obj
def put_obj(name, values, obj):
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

# and has all other members as they were
law put_past:
  for +name: String
  for +values: List<&2, Value.Json>
  for +obj: Value.Json
  for +other: String
  for +differ: {String.eq(name, other) == False{} : Bool}
  {Check.member(S.put(name, values, obj), other) == Check.member(obj, other)
    : Maybe<&2, Value.Json>}

# by the cases of values and obj, with Cells.member_past
def put_past(name, values, obj, other, differ):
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
    case Con{+value, _} Value.JObj{+members}:
      Cells.member_past(name, value, members, other, differ)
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

# --- a record's object ---

# a record is written as an object
law record_obj:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +record: {Declared.is_record(shape) == True{} : Bool}
  for +proper: {Declared.proper(shape) == True{} : Bool}
  {Json.is_obj(S.json(shape, value)) == True{} : Bool}

# a member that is no field's is not in it
law record_past:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +name: String
  for +record: {Declared.is_record(shape) == True{} : Bool}
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +past: {Declared.has(name, Declared.names(shape)) == False{} : Bool}
  {Check.member(S.json(shape, value), name) == None{}
    : Maybe<&2, Value.Json>}

# by induction on shape and value
def record_obj(shape, value, record, proper):
  match shape value:
    case S.Str{} +value:
      Empty.absurd({Json.is_obj(S.json(S.Str{}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.One{+names} +value:
      Empty.absurd({Json.is_obj(S.json(S.One{names}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Formed{+form} +value:
      Empty.absurd({Json.is_obj(S.json(S.Formed{form}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Whole{+low, +high} +value:
      Empty.absurd({Json.is_obj(S.json(S.Whole{low, high}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Signed{+low, +high} +value:
      Empty.absurd({Json.is_obj(S.json(S.Signed{low, high}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Dec{} +value:
      Empty.absurd({Json.is_obj(S.json(S.Dec{}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Flag{} +value:
      Empty.absurd({Json.is_obj(S.json(S.Flag{}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Many{+of} +value:
      Empty.absurd({Json.is_obj(S.json(S.Many{of}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Opt{+of} +value:
      Empty.absurd({Json.is_obj(S.json(S.Opt{of}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Named{+name, +of} +value:
      Empty.absurd({Json.is_obj(S.json(S.Named{name, of}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Strict{+of} +value:
      Empty.absurd({Json.is_obj(S.json(S.Strict{of}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Dict{+of} +value:
      Empty.absurd({Json.is_obj(S.json(S.Dict{of}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Obj{} +value:
      Empty.absurd({Json.is_obj(S.json(S.Obj{}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.Any{} +value:
      Empty.absurd({Json.is_obj(S.json(S.Any{}, value)) == True{} : Bool},
        Bools.impossible(record))
    case S.End{} _:
      {==}
    case S.Row{+name, _, +presence, +of, +rest} Tuple{+value, +others}:
      Equal.trans(Bool,
        Json.is_obj(S.put(name, S.write(of, S.held(presence, S.Of(of), value)),
          S.json(rest, others))), Json.is_obj(S.json(rest, others)), True{},
        put_obj(name, S.write(of, S.held(presence, S.Of(of), value)),
          S.json(rest, others)),
        record_obj(rest, others, Rows.record(name, of, rest, proper),
          Rows.proper(name, of, rest, proper)))

# by induction on shape and value
def record_past(shape, value, name, record, proper, past):
  match shape value:
    case S.Str{} +value:
      Empty.absurd({Check.member(S.json(S.Str{}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.One{+names} +value:
      Empty.absurd({Check.member(S.json(S.One{names}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Formed{+form} +value:
      Empty.absurd({Check.member(S.json(S.Formed{form}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Whole{+low, +high} +value:
      Empty.absurd({Check.member(S.json(S.Whole{low, high}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Signed{+low, +high} +value:
      Empty.absurd({Check.member(S.json(S.Signed{low, high}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Dec{} +value:
      Empty.absurd({Check.member(S.json(S.Dec{}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Flag{} +value:
      Empty.absurd({Check.member(S.json(S.Flag{}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Many{+of} +value:
      Empty.absurd({Check.member(S.json(S.Many{of}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Opt{+of} +value:
      Empty.absurd({Check.member(S.json(S.Opt{of}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Named{+label, +of} +value:
      Empty.absurd({Check.member(S.json(S.Named{label, of}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Strict{+of} +value:
      Empty.absurd({Check.member(S.json(S.Strict{of}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Dict{+of} +value:
      Empty.absurd({Check.member(S.json(S.Dict{of}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Obj{} +value:
      Empty.absurd({Check.member(S.json(S.Obj{}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.Any{} +value:
      Empty.absurd({Check.member(S.json(S.Any{}, value), name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(record))
    case S.End{} _:
      {==}
    case S.Row{+label, _, +presence, +of, +rest} Tuple{+value, +others}:
      Equal.trans(Maybe<&2, Value.Json>,
        Check.member(S.put(label, S.write(of, S.held(presence, S.Of(of),
          value)), S.json(rest, others)), name),
        Check.member(S.json(rest, others), name), None{},
        put_past(label, S.write(of, S.held(presence, S.Of(of), value)),
          S.json(rest, others), name, Text.differ_back(name, label,
            Bools.neither_left(String.eq(name, label),
              Declared.has(name, Declared.names(rest)), past))),
        record_past(rest, others, name, Rows.record(label, of, rest, proper),
          Rows.proper(label, of, rest, proper),
          Bools.neither_right(String.eq(name, label),
            Declared.has(name, Declared.names(rest)), past)))

# the first of some values is written before the others
law write_cons:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +more: List<&2, S.Of(shape)>
  {S.write(shape, value <> more)
    == S.json(shape, value) <> S.write(shape, more) : List<&2, Value.Json>}

# by the cases of shape and value
def write_cons(shape, value, more):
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
