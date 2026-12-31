# proofs of laws/ValuesAreWrittenAsJson.bend
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../laws/ValuesAreWrittenAsJson.bend as Laws
import ../src/facts/defs/values.bend as Defs
import ../src/shape.bend as S
import ../src/flat.bend as Flat
import ../src/facts/writes.bend as Writes
import ../src/facts/wrote.bend as Wrote

# values are written one by one
law each_written:
  for +shape: S.Shape
  for +values: List<&2, S.Of(shape)>
  {S.write(shape, values) == Defs.each_json(shape, values)
    : List<&2, Value.Json>}

def each_written(shape, values):
  match values:
    case Nil{}:
      Writes.write_none(shape)
    case Con{+value, +more}:
      Equal.trans(List<&2, Value.Json>, S.write(shape, value <> more),
        S.json(shape, value) <> S.write(shape, more),
        S.json(shape, value) <> Defs.each_json(shape, more),
        Writes.write_cons(shape, value, more),
        Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>,
          xx => S.json(shape, value) <> xx, S.write(shape, more),
          Defs.each_json(shape, more), each_written(shape, more)))

# nothing put before an object leaves it as it is
law put_nothing:
  for +name: String
  for +obj: Value.Json
  {S.put(name, Nil{}, obj) == obj : Value.Json}

def put_nothing(name, obj):
  {==}

# one value put before an object, as it is written
law put_written:
  for +name: String
  for +of: S.Shape
  for +value: S.Of(of)
  for +obj: Value.Json
  {S.put(name, S.write(of, [value]), obj) == S.put(name, [S.json(of, value)],
    obj) : Value.Json}

def put_written(name, of, value, obj):
  Equal.cong(List<&2, Value.Json>, Value.Json, xx => S.put(name, xx, obj),
    S.write(of, [value]), [S.json(of, value)], Writes.write_one(of, value))

def Laws.text_written(_names, _value):
  ({==}, {==})

def Laws.formed_written(_form, _value):
  {==}

def Laws.whole_written(_low, _high, _value):
  {==}

def Laws.signed_written(_low, _high, _value):
  {==}

def Laws.decimal_written(_digits):
  {==}

def Laws.flag_written(_value):
  {==}

def Laws.list_written(of, values):
  Equal.cong(List<&2, Value.Json>, Value.Json, xx => Json.arr(xx),
    S.write(of, values), Defs.each_json(of, values), each_written(of, values))

def Laws.nullable_written(of, _value):
  (Equal.cong(List<&2, Value.Json>, Value.Json, xx => S.head(xx),
    S.write(of, Nil{}), Nil{}, Writes.write_none(of)), {==})

def Laws.named_written(_name, _of, _value):
  {==}

def Laws.any_written(_value):
  ({==}, {==})

def Laws.end_written(_value):
  {==}

def Laws.needed_written(name, _says, of, rest, value, others):
  put_written(name, of, value, S.json(rest, others))

def Laws.default_written(name, _says, _default, of, rest, value, others):
  put_written(name, of, value, S.json(rest, others))

def Laws.optional_written(name, _says, of, rest, value, others):
  put_written(name, of, value, S.json(rest, others))

def Laws.none_left_out(name, _says, of, rest, others):
  Equal.trans(Value.Json,
    S.put(name, S.write(of, Nil{}), S.json(rest, others)),
    S.put(name, Nil{}, S.json(rest, others)), S.json(rest, others),
    Equal.cong(List<&2, Value.Json>, Value.Json,
      xx => S.put(name, xx, S.json(rest, others)), S.write(of, Nil{}), Nil{},
      Writes.write_none(of)), put_nothing(name, S.json(rest, others)))

def Laws.put_first(_name, _value, _members):
  {==}

def Laws.text_printed(shape, value):
  Equal.cong(Value.Json, String, x => Json.print(x), Flat.json(shape, value), S.json(shape, value),
    Wrote.json_same(shape, value))

def Laws.json_given(shape, value):
  Wrote.json_same(shape, value)

def Laws.looped_written(shape, value):
  Wrote.json_same(shape, value)
