# the look-ups of headers that make no copy of a name give what the same ones
# give of headers whose names are in small letters
import Base
import ezhttp@0.60.0.0/src/http.bend as Http
import ezhttp@0.60.0.0/src/qs.bend as Qs
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0x4cb0e0d8185444cac9db14c5c6183289/src/shape.bend as S
import ../../laws/defs/Places.bend as Defs
import ../../src/input.bend as I

# from a first letter that is the same or not
law alike_after:
  for same: Bool
  for +name: String
  for +want: String
  for ih: {I.alike(name, want) == String.eq(String.to_lower(name), want) : Bool}
  {I.alike.on(same, _u => I.alike(name, want))
    == String.eq.go(String.to_lower(name), want, same) : Bool}

def alike_after(same, name, want, ih):
  match same:
    case True{}:
      ih
    case False{}:
      {==}

# a name is alike when it is the same in small letters
law alike_is:
  for +name: String
  for +want: String
  {I.alike(name, want) == String.eq(String.to_lower(name), want) : Bool}

def alike_is(name, want):
  match name want:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_, _}:
      {==}
    case SCon{_, _} SNil{}:
      {==}
    case SCon{+char, +rest} SCon{+wanted, +more}:
      alike_after(Char.is_eq(Char.to_lower(char), wanted), rest, more,
        alike_is(rest, more))

# the last value
law latest_is:
  for +headers: List<&2, Http.Header>
  for +want: String
  {I.latest(headers, want) == Qs.get(Defs.in_small(headers), want)
    : Maybe<&2, String>}

def latest_is(headers, want):
  match headers:
    case Nil{}:
      {==}
    case Con{Http.H{+name, +value}, +more}:
      %Equal.sym(Bool, I.alike(name, want),
        String.eq(String.to_lower(name), want), alike_is(name, want))
        : {Qs.get.pick(I.latest(more, want), value, _)
          == Qs.get.pick(Qs.get(Defs.in_small(more), want), value,
            String.eq(String.to_lower(name), want)) : Maybe<&2, String>}
      %latest_is(more, want)
        : {Qs.get.pick(I.latest(more, want), value,
            String.eq(String.to_lower(name), want))
          == Qs.get.pick(_, value, String.eq(String.to_lower(name), want))
          : Maybe<&2, String>}
      {==}

# all the values
law values_are:
  for +headers: List<&2, Http.Header>
  for +want: String
  {I.values(headers, want) == I.every(Defs.in_small(headers), want)
    : List<&2, Value.Json>}

def values_are(headers, want):
  match headers:
    case Nil{}:
      {==}
    case Con{Http.H{+name, +value}, +more}:
      %Equal.sym(Bool, I.alike(name, want),
        String.eq(String.to_lower(name), want), alike_is(name, want))
        : {I.with(Value.Json, _, Json.str(value), I.values(more, want))
          == I.with(Value.Json, String.eq(String.to_lower(name), want),
            Json.str(value), I.every(Defs.in_small(more), want))
          : List<&2, Value.Json>}
      %values_are(more, want)
        : {I.with(Value.Json, String.eq(String.to_lower(name), want),
            Json.str(value), I.values(more, want))
          == I.with(Value.Json, String.eq(String.to_lower(name), want),
            Json.str(value), _) : List<&2, Value.Json>}
      {==}

# the last value as JSON
law texts:
  for +headers: List<&2, Http.Header>
  for +want: String
  {I.text(I.latest(headers, want)) == I.text(Qs.get(Defs.in_small(headers), want))
    : Maybe<&2, Value.Json>}

def texts(headers, want):
  Equal.cong(Maybe<&2, String>, Maybe<&2, Value.Json>, xx => I.text(xx),
    I.latest(headers, want), Qs.get(Defs.in_small(headers), want),
    latest_is(headers, want))

# so what the headers give for a name is what `in.query` gives of them
law header_is:
  for +shape: S.Shape
  for +headers: List<&2, Http.Header>
  for +want: String
  {I.in.header(shape, headers, want)
    == I.in.query(shape, Defs.in_small(headers), want) : Maybe<&2, Value.Json>}

def header_is(shape, headers, want):
  match shape:
    case S.Many{_}:
      Equal.cong(List<&2, Value.Json>, Maybe<&2, Value.Json>,
        xx => I.some.list(xx), I.values(headers, want),
        I.every(Defs.in_small(headers), want), values_are(headers, want))
    case S.Named{_, +of}:
      header_is(of, headers, want)
    case S.Opt{+of}:
      header_is(of, headers, want)
    case S.Str{}:
      texts(headers, want)
    case S.One{_}:
      texts(headers, want)
    case S.Formed{_}:
      texts(headers, want)
    case S.Whole{_, _}:
      texts(headers, want)
    case S.Signed{_, _}:
      texts(headers, want)
    case S.Dec{}:
      texts(headers, want)
    case S.Flag{}:
      texts(headers, want)
    case S.Obj{}:
      texts(headers, want)
    case S.Strict{_}:
      texts(headers, want)
    case S.Dict{_}:
      texts(headers, want)
    case S.Any{}:
      texts(headers, want)
    case S.End{}:
      texts(headers, want)
    case S.Row{_, _, _, _, _}:
      texts(headers, want)

# whether there is more than one of these
def several(found: List<&2, Value.Json>) -> Bool:
  match found:
    case Con{_, Con{_, _}}:
      True{}
    case _:
      False{}

# whether there is one of these
def some(found: List<&2, Value.Json>) -> Bool:
  match found:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

# one found or not, before what is known of the rest
law among_after:
  for hit: Bool
  for item: Value.Json
  for +found: List<&2, Value.Json>
  for +rest: Bool
  for ih: {rest == some(found) : Bool}
  {I.again.on(hit, _u => True{}, _v => rest)
    == some(I.with(Value.Json, hit, item, found)) : Bool}

def among_after(hit, item, found, rest, ih):
  match hit:
    case True{}:
      {==}
    case False{}:
      ih

# `among` is whether there is one
law among_is:
  for +headers: List<&2, Http.Header>
  for +want: String
  {I.among(headers, want) == some(I.every(Defs.in_small(headers), want)) : Bool}

def among_is(headers, want):
  match headers:
    case Nil{}:
      {==}
    case Con{Http.H{+name, +value}, +more}:
      %Equal.sym(Bool, I.alike(name, want),
        String.eq(String.to_lower(name), want), alike_is(name, want))
        : {I.again.on(_, _u => True{}, _v => I.among(more, want))
          == some(I.with(Value.Json, String.eq(String.to_lower(name), want),
            Json.str(value), I.every(Defs.in_small(more), want))) : Bool}
      among_after(String.eq(String.to_lower(name), want), Json.str(value),
        I.every(Defs.in_small(more), want), I.among(more, want),
        among_is(more, want))

# one found or not, before what is known of the rest
law again_after:
  for hit: Bool
  for item: Value.Json
  for +found: List<&2, Value.Json>
  for +one: Bool
  for +two: Bool
  for is_one: {one == some(found) : Bool}
  for is_two: {two == several(found) : Bool}
  {I.again.on(hit, _u => one, _v => two)
    == several(I.with(Value.Json, hit, item, found)) : Bool}

def again_after(hit, item, found, one, two, is_one, is_two):
  match hit found:
    case False{} _:
      is_two
    case True{} Nil{}:
      is_one
    case True{} Con{_, _}:
      is_one

# `again` is whether there are several
law again_is:
  for +headers: List<&2, Http.Header>
  for +want: String
  {I.again(headers, want) == several(I.every(Defs.in_small(headers), want)) : Bool}

def again_is(headers, want):
  match headers:
    case Nil{}:
      {==}
    case Con{Http.H{+name, +value}, +more}:
      %Equal.sym(Bool, I.alike(name, want),
        String.eq(String.to_lower(name), want), alike_is(name, want))
        : {I.again.on(_, _u => I.among(more, want), _v => I.again(more, want))
          == several(I.with(Value.Json,
            String.eq(String.to_lower(name), want), Json.str(value),
            I.every(Defs.in_small(more), want))) : Bool}
      again_after(String.eq(String.to_lower(name), want), Json.str(value),
        I.every(Defs.in_small(more), want), I.among(more, want),
        I.again(more, want), among_is(more, want), again_is(more, want))
