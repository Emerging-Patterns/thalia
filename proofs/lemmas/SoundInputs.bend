# What is read of a request for a route's inputs fits all of them, or it is
# told what is wrong.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.39.0.0/src/qs.bend as Qs
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value
import 0xb47e1897812b9b77e9549ab9c7276b88/src/shape.bend as S
import 0xb47e1897812b9b77e9549ab9c7276b88/src/check.bend as Check
import 0xb47e1897812b9b77e9549ab9c7276b88/src/facts/bools.bend as Bools
import 0xb47e1897812b9b77e9549ab9c7276b88/src/facts/sound.bend as Sound
import 0xb47e1897812b9b77e9549ab9c7276b88/src/facts/sound_leaves.bend as Leaves
import 0xb47e1897812b9b77e9549ab9c7276b88/src/facts/sound_values.bend as Values
import 0xb47e1897812b9b77e9549ab9c7276b88/src/declared.bend as Shapes
import 0xb47e1897812b9b77e9549ab9c7276b88/src/facts/defs/reads.bend as Reads
import ../../laws/defs/Fits.bend as Defs
import ../../src/input.bend as I
import ../../src/declared.bend as Declared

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
  for +proper: {Shapes.proper(shape) == True{} : Bool}
  {Reads.sound(S.Held(presence, S.Of(shape)),
    xx => Reads.fit.held(presence, shape, xx),
    I.one(place, presence, shape, name, I.Asked{path, query, Some{body}}))
    == True{} : Bool}

def one_sound(place, presence, shape, name, path, query, body, proper):
  +asked = {I.Asked{path, query, Some{body}} : I.Asked}
  +way = {[Json.str(name), Json.str(I.place.name(place))]
    : List<&2, Value.Json>}
  +got = {I.look(place, asked, shape, name) : Maybe<&2, Value.Json>}
  %one_field(place, presence, shape, name, path, query, body) :
    {Reads.sound(S.Held(presence, S.Of(shape)),
      xx => Reads.fit.held(presence, shape, xx), _) == True{} : Bool}
  Values.field_sound(presence, shape, way, got, I.source(place, asked),
    Values.read_sound(shape, Check.given(presence, way, got), proper))

# the values of all inputs, when the body is an object
law gather_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +body: Value.Json
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.gather(inputs, I.Asked{path, query, Some{body}})) == True{} : Bool}

def gather_sound(inputs, path, query, body, proper):
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{+place, S.Field{+name, +says, +presence, +shape}}, +more}:
      Sound.both_sound(S.Held(presence, S.Of(shape)), I.Given(more),
        xx => Reads.fit.held(presence, shape, xx),
        xx => Defs.fit.all(more, xx),
        xx => Defs.fit.all(
          I.Input{place, S.Field{name, says, presence, shape}} <> more, xx),
        I.one(place, presence, shape, name, I.Asked{path, query, Some{body}}),
        I.gather(more, I.Asked{path, query, Some{body}}),
        one_sound(place, presence, shape, name, path, query, body,
          Bools.left(Shapes.proper(shape), Declared.proper.all(more),
            proper)),
        gather_sound(more, path, query, body,
          Bools.right(Shapes.proper(shape), Declared.proper.all(more),
            proper)),
        xx => yy => e1 => e2 => Leaves.so_both(
          Reads.fit.held(presence, shape, xx), Defs.fit.all(more, yy), e1, e2))

# a body is an object, or it is told that it isn't
law body_at_sound:
  for +way: List<&2, Value.Json>
  for +is_empty: Bool
  for +got: Maybe<&2, Value.Json>
  {Reads.sound(Value.Json, xx => Leaves.any(Value.Json, xx),
    I.body.at(way, is_empty, got)) == True{} : Bool}

def body_at_sound(way, is_empty, got):
  match is_empty got:
    case True{} None{}:
      {==}
    case True{} Some{_}:
      {==}
    case False{} None{}:
      {==}
    case False{} Some{+value}:
      Sound.after_sound(Value.Json, xx => Leaves.any(Value.Json, xx),
        Check.not.record(Check.At{way, value}), Check.Good{value}, {==})

# a value with something wrong after it, or not
law before_sound:
  for -A: Data
  for -pa: A -> Bool
  for +got: Check.Read<A>
  for +errors: List<&2, Value.Json>
  for +hh: {Reads.sound(A, pa, got) == True{} : Bool}
  {Reads.sound(A, pa, I.before(A, got, errors)) == True{} : Bool}

def before_sound(A, pa, got, errors, hh):
  match got errors:
    case Check.Good{_} Nil{}:
      hh
    case Check.Wrong{_} Nil{}:
      hh
    case Check.Good{_} Con{_, _}:
      {==}
    case Check.Wrong{+had} Con{+error, +more}:
      Sound.told_more(had, error <> more, hh)

# the values of all inputs, whatever was read of the body
law take_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +body: Check.Read<Value.Json>
  for +known: List<&2, String>
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  for +hh: {Reads.sound(Value.Json, xx => Leaves.any(Value.Json, xx), body)
    == True{} : Bool}
  {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.take(inputs, path, query, body, known)) == True{} : Bool}

def take_sound(inputs, path, query, body, known, proper, hh):
  match body:
    case Check.Wrong{+errors}:
      Sound.after_told(I.Given(inputs), xx => Defs.fit.all(inputs, xx), errors,
        I.gather(inputs, I.Asked{path, query, None{}}), hh)
    case Check.Good{+body}:
      before_sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
        I.gather(inputs, I.Asked{path, query, Some{body}}),
        I.strays(body, known), gather_sound(inputs, path, query, body, proper))

# whatever a body's octets are parsed as
law at_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +is_empty: Bool
  for +got: Maybe<&2, Value.Json>
  for +known: List<&2, String>
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.take(inputs, path, query, I.body.at([Json.str("body")], is_empty, got),
      known)) == True{} : Bool}

def at_sound(inputs, path, query, is_empty, got, known, proper):
  take_sound(inputs, path, query,
    I.body.at([Json.str("body")], is_empty, got), known, proper,
    body_at_sound([Json.str("body")], is_empty, got))

# a body that no input is in isn't looked at
law for_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +names: List<&2, String>
  for octets: Bytes.Bytes
  for +known: List<&2, String>
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.take(inputs, path, query, I.body.for(names, octets), known))
    == True{} : Bool}

def for_sound(inputs, path, query, names, octets, known, proper):
  match names octets:
    case Nil{} _:
      take_sound(inputs, path, query, Check.Good{Json.null()}, known, proper,
        {==})
    case Con{_, _} Bytes.Bytes{+len, words}:
      at_sound(inputs, path, query, U32.is_zero(len),
        Json.parse_octets(len, words), known, proper)

# the values of all inputs of a request
law given_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for octets: Bytes.Bytes
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.given(inputs, path, query, octets)) == True{} : Bool}

def given_sound(inputs, path, query, octets, proper):
  +known = I.names(I.Body{}, inputs)
  for_sound(inputs, path, query, known, octets, known, proper)
