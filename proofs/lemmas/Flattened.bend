# The loops of src/input.bend find what the functions they stand for do.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import 0x2fe213fc28ca43d961ca4769e2026d80/src/flat.bend as Flat
import 0x2fe213fc28ca43d961ca4769e2026d80/src/facts/flat.bend as FlatFacts
import ../../src/input.bend as I

# a member more is found before those after it, whether it is one or not
law with_kept:
  for +cond: Bool
  for +item: Value.Json
  for +done: List<&2, Value.Json>
  for +more: List<&2, Value.Json>
  {List.reverse.go(&2, Value.Json, I.with(Value.Json, cond, item, done), more)
    == List.reverse.go(&2, Value.Json, done, I.with(Value.Json, cond, item, more)) : List<&2, Value.Json>}

# by whether it is one
def with_kept(cond, item, done, more):
  match cond:
    case True{}:
      {==}
    case False{}:
      {==}

# `I.strays.loop` finds what `I.strays` does, after those found
law strays_same:
  for +body: Value.Json
  for +known: List<&2, String>
  for +done: List<&2, Value.Json>
  {I.strays.loop(body, known, done)
    == List.reverse.go(&2, Value.Json, done, I.strays(body, known)) : List<&2, Value.Json>}

# `out` is what is found after this member was looked at
def After(
  +value: Value.Json,
  +known: List<&2, String>,
  +done: List<&2, Value.Json>,
  +more: Value.Json,
  +out: List<&2, Value.Json>,
  +key: String
) -> Type:
  {out == List.reverse.go(&2, Value.Json,
      I.with(Value.Json, Bool.not(List.contains(~String, ~String.eq, known, key)), I.stray(key, value), done),
      I.strays(more, known)) : List<&2, Value.Json>}

# one member, and then those after it
def one(
  +key: String,
  +value: Value.Json,
  +known: List<&2, String>,
  +done: List<&2, Value.Json>,
  +more: Value.Json,
  +out: List<&2, Value.Json>,
  next: After(value, known, done, more, out, key)
) -> {out == List.reverse.go(&2, Value.Json, done,
    I.with(Value.Json, Bool.not(List.contains(~String, ~String.eq, known, key)), I.stray(key, value),
      I.strays(more, known))) : List<&2, Value.Json>}:
  Equal.trans(List<&2, Value.Json>, out,
    List.reverse.go(&2, Value.Json,
      I.with(Value.Json, Bool.not(List.contains(~String, ~String.eq, known, key)), I.stray(key, value), done),
      I.strays(more, known)),
    List.reverse.go(&2, Value.Json, done,
      I.with(Value.Json, Bool.not(List.contains(~String, ~String.eq, known, key)), I.stray(key, value),
        I.strays(more, known))),
    next, with_kept(Bool.not(List.contains(~String, ~String.eq, known, key)), I.stray(key, value), done,
      I.strays(more, known)))

# by the body
def strays_same(body, known, done):
  match body:
    case Value.JObj{+members}:
      strays_same(members, known, done)
    case Value.JPair{+key, +value, +more}:
      +next = {I.with(Value.Json, Bool.not(List.contains(~String, ~String.eq, known, key)), I.stray(key, value), done)
        : List<&2, Value.Json>}
      one(key, value, known, done, more, I.strays.loop(more, known, next), strays_same(more, known, next))
    case Value.JBind{+src, +n, +value, +more}:
      +key = {Value.span.text(src, n) : String}
      +next = {I.with(Value.Json, Bool.not(List.contains(~String, ~String.eq, known, key)), I.stray(key, value), done)
        : List<&2, Value.Json>}
      one(key, value, known, done, more, I.strays.loop(more, known, next), strays_same(more, known, next))
    case Value.JNull{}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}

# `I.beyond` is the names of no input and then those that came twice
law beyond_same:
  for +body: Value.Json
  for +known: List<&2, String>
  {I.beyond(body, known) == List.append(&2, Value.Json, I.strays(body, known), I.doubled(body, known))
    : List<&2, Value.Json>}

# by `strays_same` and `FlatFacts.append_same`
def beyond_same(body, known):
  +two = {I.doubled(body, known) : List<&2, Value.Json>}
  %Equal.sym(List<&2, Value.Json>, I.strays.loop(body, known, Nil{}), I.strays(body, known),
      strays_same(body, known, Nil{}))
    : {Flat.append(Value.Json, _, two) == List.append(&2, Value.Json, I.strays(body, known), two)
      : List<&2, Value.Json>}
  FlatFacts.append_same(Value.Json, I.strays(body, known), two)
