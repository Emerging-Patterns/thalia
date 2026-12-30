# What is read of a request for a route's inputs fits all of them, or it is
# told what is wrong.
import Base
import ezhttp@0.36.0.0/src/qs.bend as Qs
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ../../laws/defs/Reads.bend as Defs
import ../../src/shape.bend as S
import ../../src/check.bend as Check
import ../../src/input.bend as I
import ../../src/declared.bend as Declared
import ./Bools.bend as Bools
import ./Sound.bend as Sound
import ./SoundLeaves.bend as Leaves
import ./SoundValues.bend as Values

# an input is a field, wherever it is, when the body is an object
law one_field:
  for +place: I.Place
  for +presence: S.Presence
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +body: Value.Json
  {Check.field(presence, shape,
      [Json.str(name), Json.str(I.place.name(place))],
      I.look(place, I.Asked{path, query, Some{body}}, shape, name),
      I.source(place, I.Asked{path, query, Some{body}}))
    == I.one(place, presence, shape, name, I.Asked{path, query, Some{body}})
    : Check.Read<S.Held(presence, S.Of(shape))>}

def one_field(place, _presence, _shape, _name, _path, _query, _body):
  match place:
    case I.Path{}:
      {==}
    case I.Query{}:
      {==}
    case I.Body{}:
      {==}

# an input's value, when the body is an object
law one_sound:
  for +place: I.Place
  for +presence: S.Presence
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +body: Value.Json
  for +proper: {Declared.proper(shape) == True{} : Bool}
  {Defs.sound(S.Held(presence, S.Of(shape)),
    xx => Defs.fit.held(presence, shape, xx),
    I.one(place, presence, shape, name, I.Asked{path, query, Some{body}}))
    == True{} : Bool}

def one_sound(place, presence, shape, name, path, query, body, proper):
  +asked = {I.Asked{path, query, Some{body}} : I.Asked}
  +way = {[Json.str(name), Json.str(I.place.name(place))]
    : List<&2, Value.Json>}
  +got = {I.look(place, asked, shape, name) : Maybe<&2, Value.Json>}
  %one_field(place, presence, shape, name, path, query, body) :
    {Defs.sound(S.Held(presence, S.Of(shape)),
      xx => Defs.fit.held(presence, shape, xx), _) == True{} : Bool}
  Values.field_sound(presence, shape, way, got, I.source(place, asked),
    Values.read_sound(shape, Check.given(presence, way, got), proper))

# the values of all inputs, when the body is an object
law gather_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +body: Value.Json
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  {Defs.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.gather(inputs, I.Asked{path, query, Some{body}})) == True{} : Bool}

def gather_sound(inputs, path, query, body, proper):
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{+place, S.Field{+name, +says, +presence, +shape}}, +more}:
      Sound.both_sound(S.Held(presence, S.Of(shape)), I.Given(more),
        xx => Defs.fit.held(presence, shape, xx),
        xx => Defs.fit.all(more, xx),
        xx => Defs.fit.all(
          I.Input{place, S.Field{name, says, presence, shape}} <> more, xx),
        I.one(place, presence, shape, name, I.Asked{path, query, Some{body}}),
        I.gather(more, I.Asked{path, query, Some{body}}),
        one_sound(place, presence, shape, name, path, query, body,
          Bools.left(Declared.proper(shape), Declared.proper.all(more),
            proper)),
        gather_sound(more, path, query, body,
          Bools.right(Declared.proper(shape), Declared.proper.all(more),
            proper)),
        xx => yy => e1 => e2 => Leaves.so_both(
          Defs.fit.held(presence, shape, xx), Defs.fit.all(more, yy), e1, e2))

# a body is an object, or it is told that it isn't
law body_at_sound:
  for +way: List<&2, Value.Json>
  for +txt: String
  for +got: Maybe<&2, Value.Json>
  {Defs.sound(Value.Json, xx => Leaves.any(Value.Json, xx),
    I.body.at(way, txt, got)) == True{} : Bool}

def body_at_sound(way, txt, got):
  match txt got:
    case SNil{} None{}:
      {==}
    case SNil{} Some{_}:
      {==}
    case SCon{_, _} None{}:
      {==}
    case SCon{_, _} Some{+value}:
      Sound.after_sound(Value.Json, xx => Leaves.any(Value.Json, xx),
        Check.not.record(Check.At{way, value}), Check.Good{value}, {==})

# one that no input is in isn't looked at
law body_sound:
  for +names: List<&2, String>
  for +txt: String
  {Defs.sound(Value.Json, xx => Leaves.any(Value.Json, xx),
    I.body.for(names, txt)) == True{} : Bool}

def body_sound(names, txt):
  match names:
    case Nil{}:
      {==}
    case Con{_, _}:
      body_at_sound([Json.str("body")], txt, Json.parse(txt))

# the values of all inputs, whatever was read of the body
law take_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +body: Check.Read<Value.Json>
  for +known: List<&2, String>
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  for +hh: {Defs.sound(Value.Json, xx => Leaves.any(Value.Json, xx), body)
    == True{} : Bool}
  {Defs.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.take(inputs, path, query, body, known)) == True{} : Bool}

def take_sound(inputs, path, query, body, known, proper, hh):
  match body:
    case Check.Wrong{+errors}:
      Sound.after_told(I.Given(inputs), xx => Defs.fit.all(inputs, xx), errors,
        I.gather(inputs, I.Asked{path, query, None{}}), hh)
    case Check.Good{+body}:
      Sound.before_sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
        I.gather(inputs, I.Asked{path, query, Some{body}}),
        I.strays(body, known), gather_sound(inputs, path, query, body, proper))

# the values of all inputs of a request
law given_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +txt: String
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  {Defs.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.given(inputs, path, query, txt)) == True{} : Bool}

def given_sound(inputs, path, query, txt, proper):
  +known = I.names(I.Body{}, inputs)
  take_sound(inputs, path, query, I.body.for(known, txt), known, proper,
    body_sound(known, txt))
