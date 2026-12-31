# How a value is written, shape by shape: a text as a string, a number by its
# digits, a list as an array, a record as an object with its fields' names in
# their order. A missing optional is left out of its object, not written as
# null; a nullable that is None is null. A name for a shape is its schema's
# alone. This is what others see, so it is said here word for word.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../src/facts/defs/values.bend as Defs
import ../src/form.bend as Form
import ../src/number.bend as N
import ../src/shape.bend as S
import ../main.bend as E
import ../src/flat.bend as Flat

# LAW: a text, and one of some names, is a string
law text_written:
  for +names: List<&2, String>
  for +value: String
  ({S.json(S.Str{}, value) == Json.str(value) : Value.Json}
    & {S.json(S.One{names}, value) == Json.str(value) : Value.Json})

# LAW: so is a text of a form, as it is
law formed_written:
  for +form: Form.Form
  for +value: String
  {S.json(S.Formed{form}, value) == Json.str(value) : Value.Json}

# LAW: a whole number is its digits, after a minus when it is below 0
law whole_written:
  for +low: U32
  for +high: Maybe<&2, U32>
  for +value: U32
  {S.json(S.Whole{low, high}, value) == Json.num(N.digits(value)) : Value.Json}

# LAW: a whole number that may be below 0 too
law signed_written:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  for +value: N.Int
  {S.json(S.Signed{low, high}, value) == Json.num(N.show(value)) : Value.Json}

# LAW: any other number is the digits it has
law decimal_written:
  for +digits: String
  {S.json(S.Dec{}, S.Decimal{digits}) == Json.num(digits) : Value.Json}

# LAW: true and false are those
law flag_written:
  for +value: Bool
  {S.json(S.Flag{}, value) == Json.bool(value) : Value.Json}

# LAW: a list is an array of its values, in their order
law list_written:
  for +of: S.Shape
  for +values: List<&2, S.Of(of)>
  {S.json(S.Many{of}, values) == Json.arr(Defs.each_json(of, values))
    : Value.Json}

# LAW: none is null, and some is that
law nullable_written:
  for +of: S.Shape
  for +value: S.Of(of)
  ({S.json(S.Opt{of}, None{}) == Json.null() : Value.Json}
    & {S.json(S.Opt{of}, Some{value}) == S.json(of, value) : Value.Json})

# LAW: a shape by a name is written as it is without
law named_written:
  for +name: String
  for +of: S.Shape
  for +value: S.Of(of)
  {S.json(S.Named{name, of}, value) == S.json(of, value) : Value.Json}

# LAW: an object, and any value, is itself
law any_written:
  for +value: Value.Json
  ({S.json(S.Obj{}, value) == value : Value.Json}
    & {S.json(S.Any{}, value) == value : Value.Json})

# LAW: a record without fields is an object without members
law end_written:
  for +value: Unit
  {S.json(S.End{}, value) == Value.JObj{Value.JNil{}} : Value.Json}

# LAW: a field that has to be there comes before those after it, by its name
law needed_written:
  for +name: String
  for +says: String
  for +of: S.Shape
  for +rest: S.Shape
  for +value: S.Of(of)
  for +others: S.Of(rest)
  {S.json(S.Row{name, says, S.Needed{}, of, rest}, (value, others))
    == S.put(name, [S.json(of, value)], S.json(rest, others)) : Value.Json}

# LAW: so does one with a default, whatever its value
law default_written:
  for +name: String
  for +says: String
  for +default: Value.Json
  for +of: S.Shape
  for +rest: S.Shape
  for +value: S.Of(of)
  for +others: S.Of(rest)
  {S.json(S.Row{name, says, S.Or{default}, of, rest}, (value, others))
    == S.put(name, [S.json(of, value)], S.json(rest, others)) : Value.Json}

# LAW: and an optional there is
law optional_written:
  for +name: String
  for +says: String
  for +of: S.Shape
  for +rest: S.Shape
  for +value: S.Of(of)
  for +others: S.Of(rest)
  {S.json(S.Row{name, says, S.Optional{}, of, rest}, (Some{value}, others))
    == S.put(name, [S.json(of, value)], S.json(rest, others)) : Value.Json}

# LAW: one there isn't is left out
law none_left_out:
  for +name: String
  for +says: String
  for +of: S.Shape
  for +rest: S.Shape
  for +others: S.Of(rest)
  {S.json(S.Row{name, says, S.Optional{}, of, rest}, (None{}, others))
    == S.json(rest, others) : Value.Json}

# LAW: where a member comes before the others is an object with that one first
law put_first:
  for +name: String
  for +value: Value.Json
  for +members: Value.Json
  {S.put(name, [value], Value.JObj{members})
    == Value.JObj{Value.JPair{name, value, members}} : Value.Json}

# LAW: the text of a value is that of its JSON
law text_printed:
  for +shape: S.Shape
  for +value: S.Of(shape)
  {E.print(shape, value) == Json.print(S.json(shape, value)) : String}

# LAW: a value as JSON, as an app asks for it, is that
law json_given:
  for +shape: S.Shape
  for +value: S.Of(shape)
  {E.json(shape, value) == S.json(shape, value) : Value.Json}

# LAW: a loop writes the same, so an answer may have any number of items
law looped_written:
  for +shape: S.Shape
  for +value: S.Of(shape)
  {Flat.json(shape, value) == S.json(shape, value) : Value.Json}
