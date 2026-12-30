# An input that a request doesn't have is None when it is optional, its default
# when it has one, and told of when it is needed; one that it has is what was
# sent. That is so in a path, a query and a body alike; of a body that is no
# object, that is told instead (laws/HandlersGetOnlyWhatFits.bend).
import Base
import ezhttp@0.48.0.0/src/http.bend as Http
import ezhttp@0.48.0.0/src/qs.bend as Qs
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/facts/defs/values.bend as Values
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/shape.bend as S
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/check.bend as Check
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/declared.bend as Shapes
import ../src/input.bend as I

# LAW: a missing optional is None
law missing_none:
  for +place: I.Place
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Value.Json
  for +missing: {I.look(place, I.Asked{path, query, headers, Some{body}}, shape, name)
    == None{} : Maybe<&2, Value.Json>}
  {I.one(place, S.Optional{}, shape, name, I.Asked{path, query, headers, Some{body}})
    == Check.Good{None{}} : Check.Read<Maybe<&2, S.Of(shape)>>}

# LAW: a missing one with a default is that default
law missing_default:
  for +place: I.Place
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Value.Json
  for +proper: {Shapes.proper(shape) == True{} : Bool}
  for +fit: {Values.fit(shape, [value]) == True{} : Bool}
  for +plain: {Values.plain(shape, [value]) == True{} : Bool}
  for +missing: {I.look(place, I.Asked{path, query, headers, Some{body}}, shape, name)
    == None{} : Maybe<&2, Value.Json>}
  {I.one(place, S.Or{S.json(shape, value)}, shape, name,
    I.Asked{path, query, headers, Some{body}}) == Check.Good{value}
    : Check.Read<S.Of(shape)>}

# LAW: a missing one that is needed is told of, by where it should be
law missing_told:
  for +place: I.Place
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Value.Json
  for +missing: {I.look(place, I.Asked{path, query, headers, Some{body}}, shape, name)
    == None{} : Maybe<&2, Value.Json>}
  {I.one(place, S.Needed{}, shape, name, I.Asked{path, query, headers, Some{body}})
    == Check.Wrong{[Check.missing(
      [Json.str(name), Json.str(I.place.name(place))],
      I.source(place, I.Asked{path, query, headers, Some{body}}))]}
    : Check.Read<S.Of(shape)>}

# LAW: one that is there is the value that was sent
law there_sent:
  for +place: I.Place
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +headers: List<&2, Http.Header>
  for +body: Value.Json
  for +proper: {Shapes.proper(shape) == True{} : Bool}
  for +fit: {Values.fit(shape, [value]) == True{} : Bool}
  for +plain: {Values.plain(shape, [value]) == True{} : Bool}
  for +sent: {I.look(place, I.Asked{path, query, headers, Some{body}}, shape, name)
    == Some{S.json(shape, value)} : Maybe<&2, Value.Json>}
  {I.one(place, S.Needed{}, shape, name, I.Asked{path, query, headers, Some{body}})
    == Check.Good{value} : Check.Read<S.Of(shape)>}
