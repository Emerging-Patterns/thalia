# proofs of laws/ParametersGoByName.bend
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import 0x0dcd635e47a96b010e60ca265118e226/src/shape.bend as S
import 0x0dcd635e47a96b010e60ca265118e226/src/check.bend as Check
import 0x0dcd635e47a96b010e60ca265118e226/src/declared.bend as Declared
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/bools.bend as Bools
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/cells.bend as Cells
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/rows.bend as Rows
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/text.bend as Text
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/writes.bend as Writes
import ../laws/defs/Given.bend as Given
import ../laws/ParametersGoByName.bend as Laws

# whether this is an object with its members at hand
def is_open(json: Value.Json) -> Bool:
  match json:
    case Value.JObj{_}:
      True{}
    case _:
      False{}

# one with a member more still is
law put_open:
  for name: String
  for values: List<&2, Value.Json>
  for obj: Value.Json
  for open: {is_open(obj) == True{} : Bool}
  {is_open(S.put(name, values, obj)) == True{} : Bool}

def put_open(name, values, obj, open):
  match values obj:
    case Nil{} _:
      open
    case Con{_, _} Value.JObj{_}:
      {==}
    case Con{_, _} Value.JNull{}:
      open
    case Con{_, _} Value.JBool{_}:
      open
    case Con{_, _} Value.JNum{_}:
      open
    case Con{_, _} Value.JStr{_}:
      open
    case Con{_, _} Value.JArr{_}:
      open
    case Con{_, _} Value.JNil{}:
      open
    case Con{_, _} Value.JCons{_, _}:
      open
    case Con{_, _} Value.JPair{_, _, _}:
      open
    case Con{_, _} Value.JSpan{_, _}:
      open
    case Con{_, _} Value.JBind{_, _, _, _}:
      open

# the member that was put is there under its name
law put_here:
  for +name: String
  for +value: Value.Json
  for +more: List<&2, Value.Json>
  for +obj: Value.Json
  for +open: {is_open(obj) == True{} : Bool}
  {Check.member(S.put(name, value <> more, obj), name) == Some{value}
    : Maybe<&2, Value.Json>}

def absurd(
  +name: String,
  +value: Value.Json,
  +more: List<&2, Value.Json>,
  +obj: Value.Json,
  hh: {False{} == True{} : Bool}
) -> {Check.member(S.put(name, value <> more, obj), name) == Some{value} : Maybe<&2, Value.Json>}:
  Empty.absurd({Check.member(S.put(name, value <> more, obj), name)
    == Some{value} : Maybe<&2, Value.Json>}, Bools.impossible(hh))

def put_here(name, value, more, obj, open):
  match obj:
    case Value.JObj{+members}:
      Cells.member_here(name, value, members)
    case Value.JNull{}:
      absurd(name, value, more, Value.JNull{}, open)
    case Value.JBool{+x}:
      absurd(name, value, more, Value.JBool{x}, open)
    case Value.JNum{+x}:
      absurd(name, value, more, Value.JNum{x}, open)
    case Value.JStr{+x}:
      absurd(name, value, more, Value.JStr{x}, open)
    case Value.JArr{+x}:
      absurd(name, value, more, Value.JArr{x}, open)
    case Value.JNil{}:
      absurd(name, value, more, Value.JNil{}, open)
    case Value.JCons{+x, +y}:
      absurd(name, value, more, Value.JCons{x, y}, open)
    case Value.JPair{+x, +y, +z}:
      absurd(name, value, more, Value.JPair{x, y, z}, open)
    case Value.JSpan{+x, +y}:
      absurd(name, value, more, Value.JSpan{x, y}, open)
    case Value.JBind{+x, +y, +z, +w}:
      absurd(name, value, more, Value.JBind{x, y, z, w}, open)

# a record's JSON is such an object
law record_open:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +record: {Declared.is_record(shape) == True{} : Bool}
  for +proper: {Declared.proper(shape) == True{} : Bool}
  {is_open(S.json(shape, value)) == True{} : Bool}

def no_record(
  +shape: S.Shape,
  value: S.Of(shape),
  hh: {False{} == True{} : Bool}
) -> {is_open(S.json(shape, value)) == True{} : Bool}:
  Empty.absurd({is_open(S.json(shape, value)) == True{} : Bool},
    Bools.impossible(hh))

def record_open(shape, value, record, proper):
  match shape value:
    case S.End{} _:
      {==}
    case S.Row{+name, +says, +presence, +of, +rest} +row:
      (+head, +more) = row
      put_open(name, S.write(of, S.held(presence, S.Of(of), head)),
        S.json(rest, more), record_open(rest, more,
          Rows.record(name, of, rest, proper),
          Rows.proper(name, of, rest, proper)))
    case S.Str{} value:
      no_record(S.Str{}, value, record)
    case S.One{+x} value:
      no_record(S.One{x}, value, record)
    case S.Formed{+form} value:
      no_record(S.Formed{form}, value, record)
    case S.Whole{+x, +y} value:
      no_record(S.Whole{x, y}, value, record)
    case S.Signed{+x, +y} value:
      no_record(S.Signed{x, y}, value, record)
    case S.Dec{} value:
      no_record(S.Dec{}, value, record)
    case S.Flag{} value:
      no_record(S.Flag{}, value, record)
    case S.Many{+x} value:
      no_record(S.Many{x}, value, record)
    case S.Opt{+x} value:
      no_record(S.Opt{x}, value, record)
    case S.Named{+x, +y} value:
      no_record(S.Named{x, y}, value, record)
    case S.Obj{} value:
      no_record(S.Obj{}, value, record)
    case S.Strict{+x} value:
      no_record(S.Strict{x}, value, record)
    case S.Dict{+x} value:
      no_record(S.Dict{x}, value, record)
    case S.Any{} value:
      no_record(S.Any{}, value, record)

# a field's own member: what was written of it, or none
law field_here:
  for +name: String
  for +values: List<&2, Value.Json>
  for +obj: Value.Json
  for +open: {is_open(obj) == True{} : Bool}
  for +past: {Check.member(obj, name) == None{} : Maybe<&2, Value.Json>}
  {Check.member(S.put(name, values, obj), name) == Given.one(values)
    : Maybe<&2, Value.Json>}

def field_here(name, values, obj, open, past):
  match values:
    case Nil{}:
      past
    case Con{+value, +more}:
      put_here(name, value, more, obj, open)

# the member of a name is the field's of that name, or one of the others'
law field_member:
  for +other: String
  for +name: String
  for +same: Bool
  for +is_same: {String.eq(other, name) == same : Bool}
  for +values: List<&2, Value.Json>
  for +obj: Value.Json
  for +rest: Maybe<&2, Value.Json>
  for +open: {is_open(obj) == True{} : Bool}
  for +past: {Check.member(obj, other) == None{} : Maybe<&2, Value.Json>}
  for +others: {Check.member(obj, name) == rest : Maybe<&2, Value.Json>}
  {Check.member(S.put(other, values, obj), name)
    == Bool.pick(Maybe<&2, Value.Json>, same, Given.one(values), rest)
    : Maybe<&2, Value.Json>}

def field_member(
  other,
  name,
  same,
  is_same,
  values,
  obj,
  rest,
  open,
  past,
  others
):
  match same:
    case True{}:
      Equal.trans(Maybe<&2, Value.Json>,
        Check.member(S.put(other, values, obj), name),
        Check.member(S.put(other, values, obj), other), Given.one(values),
        Equal.cong(String, Maybe<&2, Value.Json>,
          xx => Check.member(S.put(other, values, obj), xx), name, other,
          Equal.sym(String, other, name, Text.text_equal(other, name, is_same))),
        field_here(other, values, obj, open, past))
    case False{}:
      Equal.trans(Maybe<&2, Value.Json>,
        Check.member(S.put(other, values, obj), name), Check.member(obj, name),
        rest, Writes.put_past(other, values, obj, name, is_same), others)

def not_record(
  +asks: S.Shape,
  +values: S.Of(asks),
  +name: String,
  hh: {False{} == True{} : Bool}
) -> {Check.member(S.json(asks, values), name) == Given.given(asks, name, values) : Maybe<&2, Value.Json>}:
  Empty.absurd({Check.member(S.json(asks, values), name)
    == Given.given(asks, name, values) : Maybe<&2, Value.Json>},
    Bools.impossible(hh))

def Laws.member_is_given(asks, values, name, record, proper):
  match asks values:
    case S.End{} _:
      {==}
    case S.Row{+other, +says, +presence, +of, +rest} +row:
      (+head, +more) = row
      +rest_record = Rows.record(other, of, rest, proper)
      +rest_proper = Rows.proper(other, of, rest, proper)
      field_member(other, name, String.eq(other, name), {==},
        S.write(of, S.held(presence, S.Of(of), head)), S.json(rest, more),
        Given.given(rest, name, more),
        record_open(rest, more, rest_record, rest_proper),
        Writes.record_past(rest, more, other, rest_record, rest_proper,
          Rows.alone(other, of, rest, proper)),
        Laws.member_is_given(rest, more, name, rest_record, rest_proper))
    case S.Str{} +value:
      not_record(S.Str{}, value, name, record)
    case S.One{+x} +value:
      not_record(S.One{x}, value, name, record)
    case S.Formed{+form} +value:
      not_record(S.Formed{form}, value, name, record)
    case S.Whole{+x, +y} +value:
      not_record(S.Whole{x, y}, value, name, record)
    case S.Signed{+x, +y} +value:
      not_record(S.Signed{x, y}, value, name, record)
    case S.Dec{} +value:
      not_record(S.Dec{}, value, name, record)
    case S.Flag{} +value:
      not_record(S.Flag{}, value, name, record)
    case S.Many{+x} +value:
      not_record(S.Many{x}, value, name, record)
    case S.Opt{+x} +value:
      not_record(S.Opt{x}, value, name, record)
    case S.Named{+x, +y} +value:
      not_record(S.Named{x, y}, value, name, record)
    case S.Obj{} +value:
      not_record(S.Obj{}, value, name, record)
    case S.Strict{+x} +value:
      not_record(S.Strict{x}, value, name, record)
    case S.Dict{+x} +value:
      not_record(S.Dict{x}, value, name, record)
    case S.Any{} +value:
      not_record(S.Any{}, value, name, record)
