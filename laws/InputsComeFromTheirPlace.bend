# Each input is looked for by its own name in its own place, and nowhere else: a
# `path` in the parts of the path, a `query` in the query and a `body` among the
# body's members. A name that a query has twice gives its last value, or all of
# them, in their order, to an input that is a list. Errors and the document call
# the three places by the same names.
import Base
import ezhttp@0.39.0.0/src/qs.bend as Qs
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value
import 0x01090d774cdee8cae5967ca60c24784b/src/shape.bend as S
import 0x01090d774cdee8cae5967ca60c24784b/src/check.bend as Check
import ./defs/Places.bend as Defs
import ../src/input.bend as I

# LAW: an input of the path is the text at its name there
law from_path:
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +body: Maybe<&2, Value.Json>
  {I.look(I.Path{}, I.Asked{path, query, body}, shape, name)
    == Defs.as_text(Qs.get(path, name)) : Maybe<&2, Value.Json>}

# LAW: one of the query is its last text there, or all of them for a list
law from_query:
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +body: Maybe<&2, Value.Json>
  {I.look(I.Query{}, I.Asked{path, query, body}, shape, name)
    == Bool.pick(Maybe<&2, Value.Json>, Defs.is_list(shape),
      Defs.as_list(Defs.all_named(query, name)),
      Defs.as_text(Qs.get(query, name))) : Maybe<&2, Value.Json>}

# LAW: one of the body is its member of that name
law from_body:
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +body: Value.Json
  {I.look(I.Body{}, I.Asked{path, query, Some{body}}, shape, name)
    == Check.member(body, name) : Maybe<&2, Value.Json>}

# LAW: every input is read so, each by its own name, one after the other
law each_read:
  for +place: I.Place
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +shape: S.Shape
  for +more: List<&2, I.Input>
  for +asked: I.Asked
  {I.gather(I.Input{place, S.Field{name, says, presence, shape}} <> more, asked)
    == Check.both(S.Held(presence, S.Of(shape)), I.Given(more),
      I.one(place, presence, shape, name, asked), I.gather(more, asked))
    : Check.Read<I.Given(
      I.Input{place, S.Field{name, says, presence, shape}} <> more)>}

# LAW: what is found of it is read as a field, where it was found
law found_read:
  for +place: I.Place
  for +presence: S.Presence
  for +shape: S.Shape
  for +name: String
  for +path: List<&2, Qs.Kv()>
  for +query: List<&2, Qs.Kv()>
  for +body: Value.Json
  {I.one(place, presence, shape, name, I.Asked{path, query, Some{body}})
    == Check.field(presence, shape,
      [Json.str(name), Json.str(I.place.name(place))],
      I.look(place, I.Asked{path, query, Some{body}}, shape, name),
      I.source(place, I.Asked{path, query, Some{body}}))
    : Check.Read<S.Held(presence, S.Of(shape))>}

# LAW: the names of the three places
law place_names:
  for +place: I.Place
  {I.place.name(place) == Defs.called(place) : String}
