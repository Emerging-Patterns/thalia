# proofs of laws/MissingInputs.bend
import Base
import ezhttp@0.36.0.0/src/qs.bend as Qs
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ../laws/MissingInputs.bend as Laws
import ../laws/defs/Values.bend as Values
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../src/input.bend as I
import ./WrittenValuesReadBack.bend as Written
import ../laws/WrittenValuesReadBack.bend as WrittenLaws
import ./lemmas/Reads.bend as Reads
import ./lemmas/SoundInputs.bend as SoundInputs

# an input is read as a field for which this was found
law one_found:
  for +place: I.Place
  for +presence: S.Presence
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +body: Value.Json
  for +got: Maybe<&2, Value.Json>
  for +wants: Check.Read<S.Held(presence, S.Of(shape))>
  for +found: {I.look(place, I.Asked{path, query, Some{body}}, shape, name)
    == got : Maybe<&2, Value.Json>}
  for +hh: {Check.field(presence, shape,
    [Json.str(name), Json.str(I.place.name(place))], got,
    I.source(place, I.Asked{path, query, Some{body}})) == wants
    : Check.Read<S.Held(presence, S.Of(shape))>}
  {I.one(place, presence, shape, name, I.Asked{path, query, Some{body}})
    == wants : Check.Read<S.Held(presence, S.Of(shape))>}

def one_found(
  place,
  presence,
  shape,
  name,
  path,
  query,
  body,
  got,
  wants,
  found,
  hh
):
  +way = {[Json.str(name), Json.str(I.place.name(place))]
    : List<&2, Value.Json>}
  +asked = {I.Asked{path, query, Some{body}} : I.Asked}
  %SoundInputs.one_field(place, presence, shape, name, path, query, body) :
    {_ == wants : Check.Read<S.Held(presence, S.Of(shape))>}
  %Equal.sym(Maybe<&2, Value.Json>, I.look(place, asked, shape, name), got,
    found) : {Check.field(presence, shape, way, _, I.source(place, asked))
      == wants : Check.Read<S.Held(presence, S.Of(shape))>}
  hh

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

def value_there(shape, value, way, proper, fit, plain):
  Equal.cong(Check.Read<List<&2, S.Of(shape)>>, Check.Read<S.Of(shape)>,
    xx => Check.after(S.Of(shape), Nil{}, Check.first(S.Of(shape), xx)),
    Check.read(shape, [Check.At{way, S.json(shape, value)}]),
    Check.Good{[value]},
    WrittenLaws.value_back(shape, value, way, proper, fit, plain))

def Laws.missing_none(place, shape, name, path, query, body, missing):
  one_found(place, S.Optional{}, shape, name, path, query, body, None{},
    Check.Good{None{}}, missing,
    Equal.cong(Check.Read<List<&2, S.Of(shape)>>,
      Check.Read<Maybe<&2, S.Of(shape)>>,
      xx => Check.after(Maybe<&2, S.Of(shape)>, Nil{},
        Check.perhaps(S.Of(shape), xx)),
      Check.read(shape, Nil{}), Check.Good{Nil{}}, Reads.read_none(shape)))

def Laws.missing_default(
  place,
  shape,
  value,
  name,
  path,
  query,
  body,
  proper,
  fit,
  plain,
  missing
):
  one_found(place, S.Or{S.json(shape, value)}, shape, name, path, query, body,
    None{}, Check.Good{value}, missing,
    value_there(shape, value, [Json.str(name), Json.str(I.place.name(place))],
      proper, fit, plain))

def Laws.missing_told(place, shape, name, path, query, body, missing):
  +asked = {I.Asked{path, query, Some{body}} : I.Asked}
  +way = {[Json.str(name), Json.str(I.place.name(place))]
    : List<&2, Value.Json>}
  +wrong = {[Check.missing(way, I.source(place, asked))]
    : List<&2, Value.Json>}
  one_found(place, S.Needed{}, shape, name, path, query, body, None{},
    Check.Wrong{wrong}, missing,
    Equal.cong(Check.Read<List<&2, S.Of(shape)>>, Check.Read<S.Of(shape)>,
      xx => Check.after(S.Of(shape), wrong, Check.first(S.Of(shape), xx)),
      Check.read(shape, Nil{}), Check.Good{Nil{}}, Reads.read_none(shape)))

def Laws.there_sent(
  place,
  shape,
  value,
  name,
  path,
  query,
  body,
  proper,
  fit,
  plain,
  sent
):
  one_found(place, S.Needed{}, shape, name, path, query, body,
    Some{S.json(shape, value)}, Check.Good{value}, sent,
    value_there(shape, value, [Json.str(name), Json.str(I.place.name(place))],
      proper, fit, plain))
