# proofs of laws/MissingInputs.bend
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x378b2040883422522511f5be27114c6b/src/shape.bend as S
import 0x378b2040883422522511f5be27114c6b/src/check.bend as Check
import 0x378b2040883422522511f5be27114c6b/src/facts.bend as Facts
import ../laws/MissingInputs.bend as Laws
import ../src/input.bend as I
import ./lemmas/SoundInputs.bend as SoundInputs

# an input is read as a field for which this was found
law one_found:
  for +place: I.Place
  for +presence: S.Presence
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Value.Json
  for +got: Maybe<&2, Value.Json>
  for +wants: Check.Read<S.Held(presence, S.Of(shape))>
  for +found: {I.look(place, I.Asked{path, query, headers, Some{body}}, shape, name)
    == got : Maybe<&2, Value.Json>}
  for +hh: {Check.field(presence, shape,
    [Json.str(name), Json.str(I.place.name(place))], got,
    I.source(place, I.Asked{path, query, headers, Some{body}})) == wants
    : Check.Read<S.Held(presence, S.Of(shape))>}
  {I.one(place, presence, shape, name, I.Asked{path, query, headers, Some{body}})
    == wants : Check.Read<S.Held(presence, S.Of(shape))>}

def one_found(
  place,
  presence,
  shape,
  name,
  path,
  query,
  headers,
  body,
  got,
  wants,
  found,
  hh
):
  +way = {[Json.str(name), Json.str(I.place.name(place))]
    : List<&2, Value.Json>}
  +asked = {I.Asked{path, query, headers, Some{body}} : I.Asked}
  %SoundInputs.one_field(place, presence, shape, name, path, query, headers, body) :
    {_ == wants : Check.Read<S.Held(presence, S.Of(shape))>}
  %Equal.sym(Maybe<&2, Value.Json>, I.look(place, asked, shape, name), got,
    found) : {Check.field(presence, shape, way, _, I.source(place, asked))
      == wants : Check.Read<S.Held(presence, S.Of(shape))>}
  hh

def Laws.missing_none(place, shape, name, path, query, headers, body, missing):
  one_found(place, S.Optional{}, shape, name, path, query, headers, body, None{},
    Check.Good{None{}}, missing,
    Facts.missing_none(shape, [Json.str(name), Json.str(I.place.name(place))],
      I.source(place, I.Asked{path, query, headers, Some{body}})))

def Laws.missing_default(
  place,
  shape,
  value,
  name,
  path,
  query,
  headers,
  body,
  proper,
  fit,
  plain,
  missing
):
  one_found(place, S.Or{S.json(shape, value)}, shape, name, path, query, headers, body,
    None{}, Check.Good{value}, missing,
    Facts.missing_default(shape, value,
      [Json.str(name), Json.str(I.place.name(place))],
      I.source(place, I.Asked{path, query, headers, Some{body}}), proper, fit, plain))

def Laws.missing_told(place, shape, name, path, query, headers, body, missing):
  +way = {[Json.str(name), Json.str(I.place.name(place))]
    : List<&2, Value.Json>}
  +input = {I.source(place, I.Asked{path, query, headers, Some{body}}) : Value.Json}
  one_found(place, S.Needed{}, shape, name, path, query, headers, body, None{},
    Check.Wrong{[Check.missing(way, input)]}, missing,
    Facts.missing_told(shape, way, input))

def Laws.there_sent(
  place,
  shape,
  value,
  name,
  path,
  query,
  headers,
  body,
  proper,
  fit,
  plain,
  sent
):
  one_found(place, S.Needed{}, shape, name, path, query, headers, body,
    Some{S.json(shape, value)}, Check.Good{value}, sent,
    Facts.there_read(shape, value,
      [Json.str(name), Json.str(I.place.name(place))],
      I.source(place, I.Asked{path, query, headers, Some{body}}), proper, fit, plain))
