# What is read of a request for a route's inputs fits all of them, or it is
# told what is wrong.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ezjson@1.15.0.0/src/facts/octets/held.bend as Held
import 0xb8685a1199becb25163d4313eaae360a/src/shape.bend as S
import 0xb8685a1199becb25163d4313eaae360a/src/check.bend as Check
import 0xb8685a1199becb25163d4313eaae360a/src/quick.bend as Quick
import 0xb8685a1199becb25163d4313eaae360a/src/facts.bend as Facts
import 0xb8685a1199becb25163d4313eaae360a/src/facts/bools.bend as Bools
import 0xb8685a1199becb25163d4313eaae360a/src/facts/sound.bend as Sound
import 0xb8685a1199becb25163d4313eaae360a/src/facts/sound_leaves.bend as Leaves
import 0xb8685a1199becb25163d4313eaae360a/src/facts/sound_values.bend as Values
import 0xb8685a1199becb25163d4313eaae360a/src/declared.bend as Shapes
import 0xb8685a1199becb25163d4313eaae360a/src/facts/defs/reads.bend as Reads
import ../../laws/defs/Fits.bend as Defs
import ../../src/input.bend as I
import ../../src/unicode.bend as U
import 0xb8685a1199becb25163d4313eaae360a/src/flat.bend as Flat
import 0xb8685a1199becb25163d4313eaae360a/src/facts/flat.bend as FlatFacts
import ./WalkedGiven.bend as Walked
import ./Flattened.bend as Flattened
import ../../src/declared.bend as Declared

# a field that is read quickly is the one that is read
law quick_back:
  for +place: I.Place
  for +presence: S.Presence
  for +shape: S.Shape
  for +name: String
  for +asked: I.Asked
  {Check.field(presence, shape,
      [Json.str(name), Json.str(I.place.name(place))],
      I.look(place, asked, shape, name), I.source(place, asked))
    == Quick.field(presence, shape,
      [Json.str(name), Json.str(I.place.name(place))],
      I.look(place, asked, shape, name), I.source(place, asked))
    : Check.Read<S.Held(presence, S.Of(shape))>}

# from ezschema's quick_field
def quick_back(place, presence, shape, name, asked):
  +way = {[Json.str(name), Json.str(I.place.name(place))]
    : List<&2, Value.Json>}
  +got = {I.look(place, asked, shape, name) : Maybe<&2, Value.Json>}
  +input = {I.source(place, asked) : Value.Json}
  Equal.sym(Check.Read<S.Held(presence, S.Of(shape))>,
    Quick.field(presence, shape, way, got, input),
    Check.field(presence, shape, way, got, input),
    Facts.quick_field(presence, shape, way, got, input))

# a field looked for elsewhere is read by a loop, which reads what `Check.field` does
law by_loop:
  for +place: I.Place
  for +presence: S.Presence
  for +shape: S.Shape
  for +name: String
  for +asked: I.Asked
  {Check.field(presence, shape,
      [Json.str(name), Json.str(I.place.name(place))],
      I.look(place, asked, shape, name), I.source(place, asked))
    == Flat.field(presence, shape,
      [Json.str(name), Json.str(I.place.name(place))],
      I.look(place, asked, shape, name), I.source(place, asked))
    : Check.Read<S.Held(presence, S.Of(shape))>}

# by ezschema's field_same
def by_loop(place, presence, shape, name, asked):
  +way = {[Json.str(name), Json.str(I.place.name(place))]
    : List<&2, Value.Json>}
  +got = {I.look(place, asked, shape, name) : Maybe<&2, Value.Json>}
  +input = {I.source(place, asked) : Value.Json}
  Equal.sym(Check.Read<S.Held(presence, S.Of(shape))>,
    Flat.field(presence, shape, way, got, input),
    Check.field(presence, shape, way, got, input),
    FlatFacts.field_same(presence, shape, way, got, input))

# an input is a field, wherever it is, when the body is an object
law one_field:
  for +place: I.Place
  for +presence: S.Presence
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Value.Json
  {Check.field(presence, shape,
      [Json.str(name), Json.str(I.place.name(place))],
      I.look(place, I.Asked{path, query, headers, Some{body}}, shape, name),
      I.source(place, I.Asked{path, query, headers, Some{body}}))
    == I.one(place, presence, shape, name, I.Asked{path, query, headers, Some{body}})
    : Check.Read<S.Held(presence, S.Of(shape))>}

# from ezschema's quick_field
def one_field(place, presence, shape, name, path, query, headers, body):
  match place:
    case I.Path{}:
      by_loop(I.Path{}, presence, shape, name, I.Asked{path, query, headers, Some{body}})
    case I.Query{}:
      by_loop(I.Query{}, presence, shape, name, I.Asked{path, query, headers, Some{body}})
    case I.Header{}:
      by_loop(I.Header{}, presence, shape, name, I.Asked{path, query, headers, Some{body}})
    case I.Cookie{}:
      by_loop(I.Cookie{}, presence, shape, name, I.Asked{path, query, headers, Some{body}})
    case I.Body{}:
      quick_back(I.Body{}, presence, shape, name,
        I.Asked{path, query, headers, Some{body}})

# an input's value, when the body is an object
law one_sound:
  for +place: I.Place
  for +presence: S.Presence
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Value.Json
  for +proper: {Shapes.proper(shape) == True{} : Bool}
  {Reads.sound(S.Held(presence, S.Of(shape)),
    xx => Reads.fit.held(presence, shape, xx),
    I.one(place, presence, shape, name, I.Asked{path, query, headers, Some{body}}))
    == True{} : Bool}

def one_sound(place, presence, shape, name, path, query, headers, body, proper):
  +asked = {I.Asked{path, query, headers, Some{body}} : I.Asked}
  +way = {[Json.str(name), Json.str(I.place.name(place))]
    : List<&2, Value.Json>}
  +got = {I.look(place, asked, shape, name) : Maybe<&2, Value.Json>}
  %one_field(place, presence, shape, name, path, query, headers, body) :
    {Reads.sound(S.Held(presence, S.Of(shape)),
      xx => Reads.fit.held(presence, shape, xx), _) == True{} : Bool}
  Values.field_sound(presence, shape, way, got, I.source(place, asked),
    Values.read_sound(shape, Check.given(S.sent(presence, shape), way, got), proper))

# the values of all inputs, when the body is an object
law gather_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Value.Json
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.gather(inputs, I.Asked{path, query, headers, Some{body}})) == True{} : Bool}

def gather_sound(inputs, path, query, headers, body, proper):
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{+place, S.Field{+name, +says, +presence, +shape}}, +more}:
      +head = {I.one(place, presence, shape, name, I.Asked{path, query, headers, Some{body}})
        : Check.Read<S.Held(presence, S.Of(shape))>}
      +tail = {I.gather(more, I.Asked{path, query, headers, Some{body}}) : Check.Read<I.Given(more)>}
      %Equal.sym(Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(shape)), _ => I.Given(more)>>,
          Flat.both(S.Held(presence, S.Of(shape)), I.Given(more), head, tail),
          Check.both(S.Held(presence, S.Of(shape)), I.Given(more), head, tail),
          FlatFacts.both_same(S.Held(presence, S.Of(shape)), I.Given(more), head, tail)) :
        {Reads.sound(I.Given(I.Input{place, S.Field{name, says, presence, shape}} <> more),
          xx => Defs.fit.all(I.Input{place, S.Field{name, says, presence, shape}} <> more, xx), _)
          == True{} : Bool}
      Sound.both_sound(S.Held(presence, S.Of(shape)), I.Given(more),
        xx => Reads.fit.held(presence, shape, xx),
        xx => Defs.fit.all(more, xx),
        xx => Defs.fit.all(
          I.Input{place, S.Field{name, says, presence, shape}} <> more, xx),
        I.one(place, presence, shape, name, I.Asked{path, query, headers, Some{body}}),
        I.gather(more, I.Asked{path, query, headers, Some{body}}),
        one_sound(place, presence, shape, name, path, query, headers, body,
          Bools.left(Shapes.proper(shape), Declared.proper.all(more),
            proper)),
        gather_sound(more, path, query, headers, body,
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
      %Equal.sym(List<&2, Value.Json>, Flat.append(Value.Json, had, error <> more),
          List.append(&2, Value.Json, had, error <> more), FlatFacts.append_same(Value.Json, had, error <> more)) :
        {Reads.told(_) == True{} : Bool}
      Sound.told_more(had, error <> more, hh)

# the values of all inputs, whatever was read of the body
law take_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Check.Read<Value.Json>
  for +known: List<&2, String>
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  for +hh: {Reads.sound(Value.Json, xx => Leaves.any(Value.Json, xx), body)
    == True{} : Bool}
  {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.take(inputs, path, query, headers, body, known)) == True{} : Bool}

def take_sound(inputs, path, query, headers, body, known, proper, hh):
  match body:
    case Check.Wrong{+errors}:
      Sound.after_told(I.Given(inputs), xx => Defs.fit.all(inputs, xx), errors,
        I.gather(inputs, I.Asked{path, query, headers, None{}}), hh)
    case Check.Good{+body}:
      %Equal.sym(List<&2, Value.Json>, I.beyond(body, known),
          List.append(&2, Value.Json, I.strays(body, known), I.doubled(body, known)),
          Flattened.beyond_same(body, known)) :
        {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
          I.before(I.Given(inputs), I.gather(inputs, I.Asked{path, query, headers, Some{body}}), _)) == True{} : Bool}
      before_sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
        I.gather(inputs, I.Asked{path, query, headers, Some{body}}),
        List.append(&2, Value.Json, I.strays(body, known),
          I.doubled(body, known)),
        gather_sound(inputs, path, query, headers, body, proper))

# whatever a body's octets are parsed as
law at_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +is_empty: Bool
  for +got: Maybe<&2, Value.Json>
  for +known: List<&2, String>
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.take(inputs, path, query, headers, I.body.at([Json.str("body")], is_empty, got),
      known)) == True{} : Bool}

def at_sound(inputs, path, query, headers, is_empty, got, known, proper):
  take_sound(inputs, path, query, headers,
    I.body.at([Json.str("body")], is_empty, got), known, proper,
    body_at_sound([Json.str("body")], is_empty, got))

# a body that no input is in isn't looked at
law for_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +names: List<&2, String>
  for octets: Bytes.Bytes
  for +known: List<&2, String>
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.take(inputs, path, query, headers, I.body.for(names, octets), known))
    == True{} : Bool}

def for_sound(inputs, path, query, headers, names, octets, known, proper):
  match names octets:
    case Nil{} _:
      take_sound(inputs, path, query, headers, Check.Good{Json.null()}, known, proper,
        {==})
    case Con{_, _} Bytes.Bytes{+len, words}:
      at_sound(inputs, path, query, headers, U32.is_zero(len),
        I.body.parsed(len, U.scan(len, words)), known, proper)

# of a body whose words some data says, as of one read as a value first
def held_sound(
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  -words: Array<U32>,
  held: Held.Held(words),
  +proper: {Declared.proper.all(inputs) == True{} : Bool}
) -> {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.given(inputs, path, query, headers, Bytes.Bytes{len, words})) == True{} : Bool}:
  (+tree, same) = held
  +known = {I.names(I.Body{}, inputs) : List<&2, String>}
  %same : {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.given(inputs, path, query, headers, Bytes.Bytes{len, _})) == True{} : Bool}
  %Equal.sym(Check.Read<I.Given(inputs)>, I.given(inputs, path, query, headers, Bytes.Bytes{len, Held.held(tree)}),
      I.given.tree(inputs, path, query, headers, Bytes.Bytes{len, Held.held(tree)}),
      Walked.given_held(inputs, path, query, headers, len, tree)) :
    {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx), _) == True{} : Bool}
  for_sound(inputs, path, query, headers, known, Bytes.Bytes{len, Held.held(tree)}, known, proper)

# the values of all inputs of a request
law given_sound:
  for +inputs: List<&2, I.Input>
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for octets: Bytes.Bytes
  for +proper: {Declared.proper.all(inputs) == True{} : Bool}
  {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx),
    I.given(inputs, path, query, headers, octets)) == True{} : Bool}

def given_sound(inputs, path, query, headers, octets, proper):
  match octets:
    case Bytes.Bytes{+len, words}:
      held_sound(inputs, path, query, headers, len, words, Held.is_held(words), proper)
