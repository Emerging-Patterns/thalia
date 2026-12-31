# The loops an answer goes through find what the functions they stand for do.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ../../src/value.bend as V

# `V.is_value.loop` adds to what was found whether this is a value
law is_value_same:
  for +json: Value.Json
  for +part: V.Part
  for +so: Bool
  {V.is_value.loop(json, part, so) == Bool.and(so, V.is_value(json, part)) : Bool}

# `so` and true is `so`
def and_true(+so: Bool) -> {so == Bool.and(so, True{}) : Bool}:
  match so:
    case True{}:
      {==}
    case False{}:
      {==}

# `so` and false is false
def and_false(+so: Bool) -> {False{} == Bool.and(so, False{}) : Bool}:
  match so:
    case True{}:
      {==}
    case False{}:
      {==}

# and, however it is taken together
def assoc(
  +one: Bool,
  +two: Bool,
  +three: Bool
) -> {Bool.and(Bool.and(one, two), three) == Bool.and(one, Bool.and(two, three)) : Bool}:
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# two in a row, the first found by the loop
def two(
  +head: Value.Json,
  +tail: Value.Json,
  +part: V.Part,
  +so: Bool,
  +got: Bool,
  +first: {got == Bool.and(so, V.is_value(head, V.Whole{})) : Bool},
  next: {V.is_value.loop(tail, part, got) == Bool.and(got, V.is_value(tail, part)) : Bool}
) -> {V.is_value.loop(tail, part, got) == Bool.and(so, Bool.and(V.is_value(head, V.Whole{}), V.is_value(tail, part)))
  : Bool}:
  Equal.trans(Bool, V.is_value.loop(tail, part, got), Bool.and(got, V.is_value(tail, part)),
    Bool.and(so, Bool.and(V.is_value(head, V.Whole{}), V.is_value(tail, part))), next,
    Equal.trans(Bool, Bool.and(got, V.is_value(tail, part)),
      Bool.and(Bool.and(so, V.is_value(head, V.Whole{})), V.is_value(tail, part)),
      Bool.and(so, Bool.and(V.is_value(head, V.Whole{}), V.is_value(tail, part))),
      Equal.cong(Bool, Bool, x => Bool.and(x, V.is_value(tail, part)), got, Bool.and(so, V.is_value(head, V.Whole{})),
        first),
      assoc(so, V.is_value(head, V.Whole{}), V.is_value(tail, part))))

# by the value and where it stands
def is_value_same(json, part, so):
  match json part:
    case Value.JArr{+items} V.Whole{}:
      is_value_same(items, V.Items{}, so)
    case Value.JObj{+members} V.Whole{}:
      is_value_same(members, V.Members{}, so)
    case Value.JCons{+head, +tail} V.Items{}:
      +got = {V.is_value.loop(head, V.Whole{}, so) : Bool}
      two(head, tail, V.Items{}, so, got, is_value_same(head, V.Whole{}, so), is_value_same(tail, V.Items{}, got))
    case Value.JPair{_, +value, +more} V.Members{}:
      +got = {V.is_value.loop(value, V.Whole{}, so) : Bool}
      two(value, more, V.Members{}, so, got, is_value_same(value, V.Whole{}, so), is_value_same(more, V.Members{}, got))
    case Value.JBind{_, _, +value, +more} V.Members{}:
      +got = {V.is_value.loop(value, V.Whole{}, so) : Bool}
      two(value, more, V.Members{}, so, got, is_value_same(value, V.Whole{}, so), is_value_same(more, V.Members{}, got))
    case Value.JNull{} V.Whole{}:
      and_true(so)
    case Value.JNull{} V.Items{}:
      and_false(so)
    case Value.JNull{} V.Members{}:
      and_false(so)
    case Value.JNil{} V.Whole{}:
      and_false(so)
    case Value.JNil{} V.Items{}:
      and_true(so)
    case Value.JNil{} V.Members{}:
      and_true(so)
    case Value.JBool{_} V.Whole{}:
      and_true(so)
    case Value.JBool{_} V.Items{}:
      and_false(so)
    case Value.JBool{_} V.Members{}:
      and_false(so)
    case Value.JNum{_} V.Whole{}:
      {==}
    case Value.JNum{_} V.Items{}:
      and_false(so)
    case Value.JNum{_} V.Members{}:
      and_false(so)
    case Value.JStr{_} V.Whole{}:
      and_true(so)
    case Value.JStr{_} V.Items{}:
      and_false(so)
    case Value.JStr{_} V.Members{}:
      and_false(so)
    case Value.JArr{_} V.Items{}:
      and_false(so)
    case Value.JArr{_} V.Members{}:
      and_false(so)
    case Value.JObj{_} V.Items{}:
      and_false(so)
    case Value.JObj{_} V.Members{}:
      and_false(so)
    case Value.JCons{_, _} V.Whole{}:
      and_false(so)
    case Value.JCons{_, _} V.Members{}:
      and_false(so)
    case Value.JPair{_, _, _} V.Whole{}:
      and_false(so)
    case Value.JPair{_, _, _} V.Items{}:
      and_false(so)
    case Value.JSpan{_, _} V.Whole{}:
      and_true(so)
    case Value.JSpan{_, _} V.Items{}:
      and_false(so)
    case Value.JSpan{_, _} V.Members{}:
      and_false(so)
    case Value.JBind{_, _, _, _} V.Whole{}:
      and_false(so)
    case Value.JBind{_, _, _, _} V.Items{}:
      and_false(so)
