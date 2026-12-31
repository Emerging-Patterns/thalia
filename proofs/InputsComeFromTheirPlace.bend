# proofs of laws/InputsComeFromTheirPlace.bend
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/check.bend as Check
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/shape.bend as S
import ../laws/InputsComeFromTheirPlace.bend as Laws
import ../laws/defs/Places.bend as Defs
import ../src/input.bend as I
import ./lemmas/Headers.bend as Looked
import ../src/cookies.bend as Cookies
import ./lemmas/SoundInputs.bend as SoundInputs
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/facts/flat.bend as FlatFacts

# a text there may be is the same JSON
law text_as:
  for got: Maybe<&2, String>
  {I.text(got) == Defs.as_text(got) : Maybe<&2, Value.Json>}

def text_as(got):
  match got:
    case None{}:
      {==}
    case Some{_}:
      {==}

# so are some values
law list_as:
  for values: List<&2, Value.Json>
  {I.some.list(values) == Defs.as_list(values) : Maybe<&2, Value.Json>}

def list_as(values):
  match values:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# one more value, or not
law with_as:
  for cond: Bool
  for +value: Value.Json
  for +more: List<&2, Value.Json>
  for +rest: List<&2, Value.Json>
  for +same: {more == rest : List<&2, Value.Json>}
  {I.with(Value.Json, cond, value, more)
    == Bool.pick(List<&2, Value.Json>, cond, value <> rest, rest)
    : List<&2, Value.Json>}

def with_as(cond, value, more, rest, same):
  match cond:
    case True{}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, xx => value <> xx,
        more, rest, same)
    case False{}:
      same

# every value of a name is found
law every_as:
  for +pairs: List<&2, Qs.Kv()>
  for +name: String
  {I.every(pairs, name) == Defs.all_named(pairs, name) : List<&2, Value.Json>}

def every_as(pairs, name):
  match pairs:
    case Nil{}:
      {==}
    case Con{Tuple{+key, +value}, +more}:
      with_as(String.eq(key, name), Json.str(value), I.every(more, name),
        Defs.all_named(more, name), every_as(more, name))

# what a query gives
law query_as:
  for +shape: S.Shape
  for +pairs: List<&2, Qs.Kv()>
  for +name: String
  {I.in.query(shape, pairs, name)
    == Bool.pick(Maybe<&2, Value.Json>, Defs.is_list(shape),
      Defs.as_list(Defs.all_named(pairs, name)),
      Defs.as_text(Qs.get(pairs, name))) : Maybe<&2, Value.Json>}

def query_as(shape, pairs, name):
  match shape:
    case S.Many{_}:
      Equal.trans(Maybe<&2, Value.Json>, I.some.list(I.every(pairs, name)),
        Defs.as_list(I.every(pairs, name)),
        Defs.as_list(Defs.all_named(pairs, name)),
        list_as(I.every(pairs, name)),
        Equal.cong(List<&2, Value.Json>, Maybe<&2, Value.Json>,
          xx => Defs.as_list(xx), I.every(pairs, name),
          Defs.all_named(pairs, name), every_as(pairs, name)))
    case S.Named{_, +of}:
      query_as(of, pairs, name)
    case S.Opt{+of}:
      query_as(of, pairs, name)
    case S.Str{}:
      text_as(Qs.get(pairs, name))
    case S.One{_}:
      text_as(Qs.get(pairs, name))
    case S.Formed{_}:
      text_as(Qs.get(pairs, name))
    case S.Whole{_, _}:
      text_as(Qs.get(pairs, name))
    case S.Signed{_, _}:
      text_as(Qs.get(pairs, name))
    case S.Dec{}:
      text_as(Qs.get(pairs, name))
    case S.Flag{}:
      text_as(Qs.get(pairs, name))
    case S.Obj{}:
      text_as(Qs.get(pairs, name))
    case S.Strict{_}:
      text_as(Qs.get(pairs, name))
    case S.Dict{_}:
      text_as(Qs.get(pairs, name))
    case S.Any{}:
      text_as(Qs.get(pairs, name))
    case S.End{}:
      text_as(Qs.get(pairs, name))
    case S.Row{_, _, _, _, _}:
      text_as(Qs.get(pairs, name))

def Laws.from_path(_shape, name, path, _query, _headers, _body):
  text_as(Qs.get(path, name))

def Laws.from_query(shape, name, _path, query, headers, _body):
  query_as(shape, query, name)

def Laws.from_header(shape, name, _path, _query, headers, _body):
  Equal.trans(Maybe<&2, Value.Json>,
    I.in.header(shape, headers, String.to_lower(name)),
    I.in.query(shape, Defs.in_small(headers), String.to_lower(name)),
    Bool.pick(Maybe<&2, Value.Json>, Defs.is_list(shape),
      Defs.as_list(Defs.all_named(Defs.in_small(headers),
        String.to_lower(name))),
      Defs.as_text(Qs.get(Defs.in_small(headers), String.to_lower(name)))),
    Looked.header_is(shape, headers, String.to_lower(name)),
    query_as(shape, Defs.in_small(headers), String.to_lower(name)))

# the first of some values is the law's
law head_is:
  for +values: List<&2, Value.Json>
  {I.head(values) == Defs.first_of(values) : Maybe<&2, Value.Json>}

def head_is(values):
  match values:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# so of the same values it is the same
law head_as:
  for +values: List<&2, Value.Json>
  for +same: List<&2, Value.Json>
  for +equal: {values == same : List<&2, Value.Json>}
  {I.head(values) == Defs.first_of(same) : Maybe<&2, Value.Json>}

def head_as(values, same, equal):
  %equal : {I.head(values) == Defs.first_of(_) : Maybe<&2, Value.Json>}
  head_is(values)

# what the cookies give
law cookie_as:
  for +shape: S.Shape
  for +pairs: List<&2, Qs.Kv()>
  for +name: String
  {I.in.cookie(shape, pairs, name)
    == Bool.pick(Maybe<&2, Value.Json>, Defs.is_list(shape),
      Defs.as_list(Defs.all_named(pairs, name)),
      Defs.first_of(Defs.all_named(pairs, name))) : Maybe<&2, Value.Json>}

def cookie_as(shape, pairs, name):
  match shape:
    case S.Many{_}:
      Equal.trans(Maybe<&2, Value.Json>, I.some.list(I.every(pairs, name)),
        Defs.as_list(I.every(pairs, name)),
        Defs.as_list(Defs.all_named(pairs, name)),
        list_as(I.every(pairs, name)),
        Equal.cong(List<&2, Value.Json>, Maybe<&2, Value.Json>,
          xx => Defs.as_list(xx), I.every(pairs, name),
          Defs.all_named(pairs, name), every_as(pairs, name)))
    case S.Named{_, +of}:
      cookie_as(of, pairs, name)
    case S.Opt{+of}:
      cookie_as(of, pairs, name)
    case S.Str{}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.One{_}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.Formed{_}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.Whole{_, _}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.Signed{_, _}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.Dec{}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.Flag{}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.Obj{}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.Strict{_}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.Dict{_}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.Any{}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.End{}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))
    case S.Row{_, _, _, _, _}:
      head_as(I.every(pairs, name), Defs.all_named(pairs, name),
        every_as(pairs, name))

def Laws.from_cookie(shape, name, _path, _query, headers, _body):
  cookie_as(shape, Cookies.cookies(headers), name)

def Laws.from_body(_shape, _name, _path, _query, _headers, _body):
  {==}

def Laws.each_read(place, name, _says, presence, shape, more, asked):
  FlatFacts.both_same(S.Held(presence, S.Of(shape)), I.Given(more),
    I.one(place, presence, shape, name, asked), I.gather(more, asked))

def Laws.found_read(place, presence, shape, name, path, query, headers, body):
  Equal.sym(Check.Read<S.Held(presence, S.Of(shape))>,
    Check.field(presence, shape,
      [Json.str(name), Json.str(I.place.name(place))],
      I.look(place, I.Asked{path, query, headers, Some{body}}, shape, name),
      I.source(place, I.Asked{path, query, headers, Some{body}})),
    I.one(place, presence, shape, name, I.Asked{path, query, headers, Some{body}}),
    SoundInputs.one_field(place, presence, shape, name, path, query, headers, body))

def Laws.place_names(place):
  match place:
    case I.Path{}:
      {==}
    case I.Query{}:
      {==}
    case I.Header{}:
      {==}
    case I.Cookie{}:
      {==}
    case I.Body{}:
      {==}
