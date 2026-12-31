# a header that two of a request's headers are for is seen to come twice
import Base
import ezhttp@0.60.0.0/src/http.bend as Http
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xe874da84a0dd8fc9b3f85409223eca65/src/shape.bend as S
import 0xe874da84a0dd8fc9b3f85409223eca65/src/facts/bools.bend as Bools
import ../../src/input.bend as I

# whether there is one of these
def some(found: List<&2, Value.Json>) -> Bool:
  match found:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

# one more before some makes several
law one_more:
  for item: Value.Json
  for found: List<&2, Value.Json>
  for has: {some(found) == True{} : Bool}
  {I.several(item <> found) == True{} : Bool}

def one_more(item, found, has):
  match found:
    case Nil{}:
      Empty.absurd({I.several([item]) == True{} : Bool}, Bools.impossible(has))
    case Con{_, _}:
      {==}

# several stay so with one more or not
law kept_several:
  for hit: Bool
  for item: Value.Json
  for +found: List<&2, Value.Json>
  for two: {I.several(found) == True{} : Bool}
  {I.several(I.with(Value.Json, hit, item, found)) == True{} : Bool}

def kept_several(hit, item, found, two):
  match hit found:
    case False{} _:
      two
    case True{} Nil{}:
      Empty.absurd({I.several([item]) == True{} : Bool}, Bools.impossible(two))
    case True{} Con{_, _}:
      {==}

# and some stay some
law kept_some:
  for hit: Bool
  for item: Value.Json
  for +found: List<&2, Value.Json>
  for has: {some(found) == True{} : Bool}
  {some(I.with(Value.Json, hit, item, found)) == True{} : Bool}

def kept_some(hit, item, found, has):
  match hit:
    case False{}:
      has
    case True{}:
      {==}

# a header of this name, in any letters, is found, wherever it is
law one_found:
  for before: List<&2, Http.Header>
  for +name: String
  for +value: String
  for +after: List<&2, Http.Header>
  for +key: String
  for +is_it: {String.eq(String.to_lower(name), key) == True{} : Bool}
  {some(I.every(I.small(List.append(&2, Http.Header, before,
    Http.H{name, value} <> after)), key)) == True{} : Bool}

def one_found(before, name, value, after, key, is_it):
  match before:
    case Nil{}:
      %Equal.sym(Bool, String.eq(String.to_lower(name), key), True{}, is_it)
        : {some(I.with(Value.Json, _, Json.str(value),
            I.every(I.small(after), key))) == True{} : Bool}
      {==}
    case Con{Http.H{+at, +held}, +more}:
      kept_some(String.eq(String.to_lower(at), key), Json.str(held),
        I.every(I.small(List.append(&2, Http.Header, more,
          Http.H{name, value} <> after)), key),
        one_found(more, name, value, after, key, is_it))

# and two are several
law two_found:
  for first: List<&2, Http.Header>
  for +one: String
  for +value: String
  for +between: List<&2, Http.Header>
  for +two: String
  for +other: String
  for +last: List<&2, Http.Header>
  for +key: String
  for +is_one: {String.eq(String.to_lower(one), key) == True{} : Bool}
  for +is_two: {String.eq(String.to_lower(two), key) == True{} : Bool}
  {I.several(I.every(I.small(List.append(&2, Http.Header, first, Http.H{one, value}
    <> List.append(&2, Http.Header, between, Http.H{two, other} <> last))), key))
    == True{} : Bool}

def two_found(first, one, value, between, two, other, last, key, is_one, is_two):
  match first:
    case Nil{}:
      %Equal.sym(Bool, String.eq(String.to_lower(one), key), True{}, is_one)
        : {I.several(I.with(Value.Json, _, Json.str(value),
            I.every(I.small(List.append(&2, Http.Header, between,
              Http.H{two, other} <> last)), key))) == True{} : Bool}
      one_more(Json.str(value),
        I.every(I.small(List.append(&2, Http.Header, between,
          Http.H{two, other} <> last)), key),
        one_found(between, two, other, last, key, is_two))
    case Con{Http.H{+at, +held}, +more}:
      kept_several(String.eq(String.to_lower(at), key), Json.str(held),
        I.every(I.small(List.append(&2, Http.Header, more, Http.H{one, value}
          <> List.append(&2, Http.Header, between, Http.H{two, other} <> last))),
          key),
        two_found(more, one, value, between, two, other, last, key, is_one,
          is_two))

# either of two that holds, holds with the other whatever it is
law or_right:
  for one: Bool
  {Bool.or(one, True{}) == True{} : Bool}

def or_right(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# an input that came twice is seen, whatever inputs are before it
law seen_after:
  for before: List<&2, I.Input>
  for +more: List<&2, I.Input>
  for +headers: List<&2, Http.Header>
  for +seen: {I.twice(more, headers) == True{} : Bool}
  {I.twice(List.append(&2, I.Input, before, more), headers) == True{} : Bool}

def seen_after(before, more, headers, seen):
  match before:
    case Nil{}:
      seen
    case Con{I.Input{I.Header{}, S.Field{+name, _, _, _}}, +others}:
      %Equal.sym(Bool, I.twice(List.append(&2, I.Input, others, more), headers),
        True{}, seen_after(others, more, headers, seen))
        : {Bool.or(I.several(I.every(I.small(headers), String.to_lower(name))), _)
          == True{} : Bool}
      or_right(I.several(I.every(I.small(headers), String.to_lower(name))))
    case Con{I.Input{I.Path{}, _}, +others}:
      seen_after(others, more, headers, seen)
    case Con{I.Input{I.Query{}, _}, +others}:
      seen_after(others, more, headers, seen)
    case Con{I.Input{I.Cookie{}, _}, +others}:
      seen_after(others, more, headers, seen)
    case Con{I.Input{I.Body{}, _}, +others}:
      seen_after(others, more, headers, seen)
