# What a request has for an input.
import Base
import ezhttp@0.54.0.0/src/http.bend as Http
import ezhttp@0.54.0.0/src/qs.bend as Qs
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc5e55043351cdf0f8efa120da1a9b207/src/shape.bend as S
import ../../src/input.bend as I

# what a place is called
def called(place: I.Place) -> String:
  match place:
    case I.Path{}:
      "path"
    case I.Query{}:
      "query"
    case I.Header{}:
      "header"
    case I.Cookie{}:
      "cookie"
    case I.Body{}:
      "body"

# a text there may be, as JSON
def as_text(got: Maybe<&2, String>) -> Maybe<&2, Value.Json>:
  match got:
    case None{}:
      None{}
    case Some{txt}:
      Some{Json.str(txt)}

# whether this is a list, by a name or not and null or not
def is_list(shape: S.Shape) -> Bool:
  match shape:
    case S.Many{_}:
      True{}
    case S.Named{_, of}:
      is_list(of)
    case S.Opt{of}:
      is_list(of)
    case _:
      False{}

# every value of a name, in their order
def all_named(pairs: List<&2, Qs.Kv()>, +name: String) -> List<&2, Value.Json>:
  match pairs:
    case Nil{}:
      Nil{}
    case Con{(key, value), more}:
      +rest = all_named(more, name)
      Bool.pick(List<&2, Value.Json>, String.eq(key, name),
        Json.str(value) <> rest, rest)

# the first of some values
def first_of(values: List<&2, Value.Json>) -> Maybe<&2, Value.Json>:
  match values:
    case Nil{}:
      None{}
    case Con{value, _}:
      Some{value}

# those values as a list, or none when there are none
def as_list(values: List<&2, Value.Json>) -> Maybe<&2, Value.Json>:
  match values:
    case Nil{}:
      None{}
    case Con{value, more}:
      Some{Json.arr(value <> more)}

# headers by their names in small letters
def in_small(headers: List<&2, Http.Header>) -> List<&2, Qs.Kv()>:
  match headers:
    case Nil{}:
      Nil{}
    case Con{Http.H{name, value}, more}:
      (String.to_lower(name), value) <> in_small(more)
