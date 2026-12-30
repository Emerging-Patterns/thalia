# An object that a record is read from has no field's name twice: the second
# member of such a name is refused, at the way to it, with its value, beside
# whatever else is wrong, at any depth. Names are compared as they are read, so
# "a" and its escape are the same. A name that no field has may come as often as
# it likes, and is treated as any other member that no field has. An object with
# no field's name twice is read as if the check were not there.
#
# What is taken as raw JSON (S.Obj, S.Any) is handed on as it is, repeats and
# all: no record is read from it.
#
# also rests on: laws/QuickReadingIsReading.bend, so what is read quickly is
# refused the same
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../src/shape.bend as S

# LAW: a record that is read had none of its names twice
law read_once:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +members: Value.Json
  for +values: List<&2, S.Of(shape)>
  for +name: String
  for +declared: {Declared.has(name, Declared.names(shape)) == True{} : Bool}
  for +good: {Check.read(shape, [Check.At{way, Value.JObj{members}}])
    == Check.Good{values} : Check.Read<List<&2, S.Of(shape)>>}
  {Check.second(members, name) == None{} : Maybe<&2, Value.Json>}

# LAW: what is wrong with a record has what is told of each of its names that is
# there twice, among all else
law record_tells:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +name: String
  for +declared: {Declared.has(name, Declared.names(shape)) == True{} : Bool}
  Sigma<&2, &2, List<&2, Value.Json>, before =>
    Sigma<&2, &2, List<&2, Value.Json>, after =>
      {Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}]))
        == List.append(&2, Value.Json, before, List.append(&2, Value.Json,
          Check.repeated(Value.JStr{name} <> way, value, name), after))
        : List<&2, Value.Json>}>>

# LAW: a field whose name isn't there twice adds nothing to what is wrong: the
# record's errors are the field's own and those of the fields after it
law once_passes:
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +of: S.Shape
  for +rest: S.Shape
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +once: {Check.repeated(Value.JStr{name} <> way, value, name) == Nil{}
    : List<&2, Value.Json>}
  {Check.errors.of(List<&2, S.Of(S.Row{name, says, presence, of, rest})>,
      Check.read(S.Row{name, says, presence, of, rest},
        [Check.At{way, value}]))
    == List.append(&2, Value.Json,
      Check.errors.of(S.Held(presence, S.Of(of)),
        Check.own(S.Of(of), presence, Value.JStr{name} <> way,
          Check.member(value, name), Check.At{way, value},
          Check.read(of, Check.given(S.sent(presence, of), Value.JStr{name} <> way,
            Check.member(value, name))))),
      Check.errors.of(List<&2, S.Of(rest)>,
        Check.read(rest, [Check.At{way, value}])))
    : List<&2, Value.Json>}

# LAW: past a member of another name, the second of a name is that of the rest
law second_skips:
  for +key: String
  for +value: Value.Json
  for +more: Value.Json
  for +name: String
  for +differ: {String.eq(key, name) == False{} : Bool}
  {Check.second(Value.JPair{key, value, more}, name)
    == Check.second(more, name) : Maybe<&2, Value.Json>}

# LAW: past the first member of a name, the next one of it is the second
law second_takes:
  for +value: Value.Json
  for +more: Value.Json
  for +name: String
  {Check.second(Value.JPair{name, value, more}, name)
    == Check.member(Value.JObj{more}, name) : Maybe<&2, Value.Json>}
