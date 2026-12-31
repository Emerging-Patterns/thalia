# The loops an answer goes through find what the functions they stand for do.
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import ../../src/value.bend as V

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

# `V.is_value.loop` adds to what was found whether all that is left is one
law looped:
  for +fuel: Nat
  for +left: List<&2, V.Left>
  for +so: Bool
  {V.is_value.loop(fuel, left, so) == Bool.and(so, V.is_value.all(left)) : Bool}

# by the fuel, a step at a time
def looped(fuel, left, so):
  match fuel left:
    case 0n Nil{}:
      and_true(so)
    case 1n+_ Nil{}:
      and_true(so)
    case 0n Con{_, _}:
      {==}
    case 1n+less Con{V.Left{Value.JNull{}, V.Whole{}}, +rest}:
      looped(less, rest, so)
    case 1n+_ Con{V.Left{Value.JNull{}, V.Items{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JNull{}, V.Members{}}, _}:
      and_false(so)
    case 1n+less Con{V.Left{Value.JBool{_}, V.Whole{}}, +rest}:
      looped(less, rest, so)
    case 1n+_ Con{V.Left{Value.JBool{_}, V.Items{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JBool{_}, V.Members{}}, _}:
      and_false(so)
    case 1n+less Con{V.Left{Value.JNum{+raw}, V.Whole{}}, +rest}:
      +ok = {Value.num.ok(raw) : Bool}
      +got = {Bool.and(so, ok) : Bool}
      Equal.trans(Bool, V.is_value.loop(less, rest, got), Bool.and(got, V.is_value.all(rest)),
        Bool.and(so, Bool.and(ok, V.is_value.all(rest))), looped(less, rest, got),
        assoc(so, ok, V.is_value.all(rest)))
    case 1n+_ Con{V.Left{Value.JNum{_}, V.Items{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JNum{_}, V.Members{}}, _}:
      and_false(so)
    case 1n+less Con{V.Left{Value.JStr{_}, V.Whole{}}, +rest}:
      looped(less, rest, so)
    case 1n+_ Con{V.Left{Value.JStr{_}, V.Items{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JStr{_}, V.Members{}}, _}:
      and_false(so)
    case 1n+less Con{V.Left{Value.JArr{+cells}, V.Whole{}}, +rest}:
      looped(less, V.Left{cells, V.Items{}} <> rest, so)
    case 1n+_ Con{V.Left{Value.JArr{_}, V.Items{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JArr{_}, V.Members{}}, _}:
      and_false(so)
    case 1n+less Con{V.Left{Value.JObj{+cells}, V.Whole{}}, +rest}:
      looped(less, V.Left{cells, V.Members{}} <> rest, so)
    case 1n+_ Con{V.Left{Value.JObj{_}, V.Items{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JObj{_}, V.Members{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JNil{}, V.Whole{}}, _}:
      and_false(so)
    case 1n+less Con{V.Left{Value.JNil{}, V.Items{}}, +rest}:
      looped(less, rest, so)
    case 1n+less Con{V.Left{Value.JNil{}, V.Members{}}, +rest}:
      looped(less, rest, so)
    case 1n+_ Con{V.Left{Value.JCons{_, _}, V.Whole{}}, _}:
      and_false(so)
    case 1n+less Con{V.Left{Value.JCons{+hd, +tl}, V.Items{}}, +rest}:
      +a = {V.is_value(hd, V.Whole{}) : Bool}
      +b = {V.is_value(tl, V.Items{}) : Bool}
      +c = {V.is_value.all(rest) : Bool}
      +next = {V.Left{hd, V.Whole{}} <> V.Left{tl, V.Items{}} <> rest : List<&2, V.Left>}
      Equal.trans(Bool, V.is_value.loop(less, next, so), Bool.and(so, Bool.and(a, Bool.and(b, c))),
        Bool.and(so, Bool.and(Bool.and(a, b), c)), looped(less, next, so),
        Equal.cong(Bool, Bool, x => Bool.and(so, x), Bool.and(a, Bool.and(b, c)), Bool.and(Bool.and(a, b), c),
          Equal.sym(Bool, Bool.and(Bool.and(a, b), c), Bool.and(a, Bool.and(b, c)), assoc(a, b, c))))
    case 1n+_ Con{V.Left{Value.JCons{_, _}, V.Members{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JPair{_, _, _}, V.Whole{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JPair{_, _, _}, V.Items{}}, _}:
      and_false(so)
    case 1n+less Con{V.Left{Value.JPair{_, +hd, +tl}, V.Members{}}, +rest}:
      +a = {V.is_value(hd, V.Whole{}) : Bool}
      +b = {V.is_value(tl, V.Members{}) : Bool}
      +c = {V.is_value.all(rest) : Bool}
      +next = {V.Left{hd, V.Whole{}} <> V.Left{tl, V.Members{}} <> rest : List<&2, V.Left>}
      Equal.trans(Bool, V.is_value.loop(less, next, so), Bool.and(so, Bool.and(a, Bool.and(b, c))),
        Bool.and(so, Bool.and(Bool.and(a, b), c)), looped(less, next, so),
        Equal.cong(Bool, Bool, x => Bool.and(so, x), Bool.and(a, Bool.and(b, c)), Bool.and(Bool.and(a, b), c),
          Equal.sym(Bool, Bool.and(Bool.and(a, b), c), Bool.and(a, Bool.and(b, c)), assoc(a, b, c))))
    case 1n+less Con{V.Left{Value.JSpan{_, _}, V.Whole{}}, +rest}:
      looped(less, rest, so)
    case 1n+_ Con{V.Left{Value.JSpan{_, _}, V.Items{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JSpan{_, _}, V.Members{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JBind{_, _, _, _}, V.Whole{}}, _}:
      and_false(so)
    case 1n+_ Con{V.Left{Value.JBind{_, _, _, _}, V.Items{}}, _}:
      and_false(so)
    case 1n+less Con{V.Left{Value.JBind{_, _, +hd, +tl}, V.Members{}}, +rest}:
      +a = {V.is_value(hd, V.Whole{}) : Bool}
      +b = {V.is_value(tl, V.Members{}) : Bool}
      +c = {V.is_value.all(rest) : Bool}
      +next = {V.Left{hd, V.Whole{}} <> V.Left{tl, V.Members{}} <> rest : List<&2, V.Left>}
      Equal.trans(Bool, V.is_value.loop(less, next, so), Bool.and(so, Bool.and(a, Bool.and(b, c))),
        Bool.and(so, Bool.and(Bool.and(a, b), c)), looped(less, next, so),
        Equal.cong(Bool, Bool, x => Bool.and(so, x), Bool.and(a, Bool.and(b, c)), Bool.and(Bool.and(a, b), c),
          Equal.sym(Bool, Bool.and(Bool.and(a, b), c), Bool.and(a, Bool.and(b, c)), assoc(a, b, c))))

# two in a row, the first found by the walk
def two(
  +fuel: Nat,
  +deep: Nat,
  +head: Value.Json,
  +tail: Value.Json,
  +part: V.Part,
  +so: Bool,
  +got: Bool,
  +first: {got == Bool.and(so, V.is_value(head, V.Whole{})) : Bool},
  next: {V.is_value.down(fuel, deep, tail, part, got) == Bool.and(got, V.is_value(tail, part)) : Bool}
) -> {V.is_value.down(fuel, deep, tail, part, got)
  == Bool.and(so, Bool.and(V.is_value(head, V.Whole{}), V.is_value(tail, part))) : Bool}:
  +one = {V.is_value(head, V.Whole{}) : Bool}
  +other = {V.is_value(tail, part) : Bool}
  Equal.trans(Bool, V.is_value.down(fuel, deep, tail, part, got), Bool.and(got, other),
    Bool.and(so, Bool.and(one, other)), next,
    Equal.trans(Bool, Bool.and(got, other), Bool.and(Bool.and(so, one), other), Bool.and(so, Bool.and(one, other)),
      Equal.cong(Bool, Bool, x => Bool.and(x, other), got, Bool.and(so, one), first),
      assoc(so, one, other)))

# `V.is_value.down` adds to what was found whether this is a value
law is_value_same:
  for +fuel: Nat
  for +deep: Nat
  for +json: Value.Json
  for +part: V.Part
  for +so: Bool
  {V.is_value.down(fuel, deep, json, part, so) == Bool.and(so, V.is_value(json, part)) : Bool}

# by the value, where it stands and how deep
def is_value_same(fuel, deep, json, part, so):
  match deep json part:
    case 0n Value.JArr{+cells} V.Whole{}:
      +one = {V.is_value(cells, V.Items{}) : Bool}
      Equal.trans(Bool, V.is_value.loop(fuel, [V.Left{cells, V.Items{}}], so), Bool.and(so, Bool.and(one, True{})),
        Bool.and(so, one), looped(fuel, [V.Left{cells, V.Items{}}], so),
        Equal.cong(Bool, Bool, x => Bool.and(so, x), Bool.and(one, True{}), one,
          Equal.sym(Bool, one, Bool.and(one, True{}), and_true(one))))
    case 1n+less Value.JArr{+cells} V.Whole{}:
      is_value_same(fuel, less, cells, V.Items{}, so)
    case 0n Value.JObj{+cells} V.Whole{}:
      +one = {V.is_value(cells, V.Members{}) : Bool}
      Equal.trans(Bool, V.is_value.loop(fuel, [V.Left{cells, V.Members{}}], so), Bool.and(so, Bool.and(one, True{})),
        Bool.and(so, one), looped(fuel, [V.Left{cells, V.Members{}}], so),
        Equal.cong(Bool, Bool, x => Bool.and(so, x), Bool.and(one, True{}), one,
          Equal.sym(Bool, one, Bool.and(one, True{}), and_true(one))))
    case 1n+less Value.JObj{+cells} V.Whole{}:
      is_value_same(fuel, less, cells, V.Members{}, so)
    case 0n Value.JNull{} V.Whole{}:
      and_true(so)
    case 0n Value.JNull{} V.Items{}:
      and_false(so)
    case 0n Value.JNull{} V.Members{}:
      and_false(so)
    case 0n Value.JBool{_} V.Whole{}:
      and_true(so)
    case 0n Value.JBool{_} V.Items{}:
      and_false(so)
    case 0n Value.JBool{_} V.Members{}:
      and_false(so)
    case 0n Value.JNum{_} V.Whole{}:
      {==}
    case 0n Value.JNum{_} V.Items{}:
      and_false(so)
    case 0n Value.JNum{_} V.Members{}:
      and_false(so)
    case 0n Value.JStr{_} V.Whole{}:
      and_true(so)
    case 0n Value.JStr{_} V.Items{}:
      and_false(so)
    case 0n Value.JStr{_} V.Members{}:
      and_false(so)
    case 0n Value.JArr{_} V.Items{}:
      and_false(so)
    case 0n Value.JArr{_} V.Members{}:
      and_false(so)
    case 0n Value.JObj{_} V.Items{}:
      and_false(so)
    case 0n Value.JObj{_} V.Members{}:
      and_false(so)
    case 0n Value.JNil{} V.Whole{}:
      and_false(so)
    case 0n Value.JNil{} V.Items{}:
      and_true(so)
    case 0n Value.JNil{} V.Members{}:
      and_true(so)
    case 0n Value.JCons{_, _} V.Whole{}:
      and_false(so)
    case 0n Value.JCons{+hd, +tl} V.Items{}:
      +got = {V.is_value.down(fuel, 0n, hd, V.Whole{}, so) : Bool}
      two(fuel, 0n, hd, tl, V.Items{}, so, got, is_value_same(fuel, 0n, hd, V.Whole{}, so),
        is_value_same(fuel, 0n, tl, V.Items{}, got))
    case 0n Value.JCons{_, _} V.Members{}:
      and_false(so)
    case 0n Value.JPair{_, _, _} V.Whole{}:
      and_false(so)
    case 0n Value.JPair{_, _, _} V.Items{}:
      and_false(so)
    case 0n Value.JPair{_, +hd, +tl} V.Members{}:
      +got = {V.is_value.down(fuel, 0n, hd, V.Whole{}, so) : Bool}
      two(fuel, 0n, hd, tl, V.Members{}, so, got, is_value_same(fuel, 0n, hd, V.Whole{}, so),
        is_value_same(fuel, 0n, tl, V.Members{}, got))
    case 0n Value.JSpan{_, _} V.Whole{}:
      and_true(so)
    case 0n Value.JSpan{_, _} V.Items{}:
      and_false(so)
    case 0n Value.JSpan{_, _} V.Members{}:
      and_false(so)
    case 0n Value.JBind{_, _, _, _} V.Whole{}:
      and_false(so)
    case 0n Value.JBind{_, _, _, _} V.Items{}:
      and_false(so)
    case 0n Value.JBind{_, _, +hd, +tl} V.Members{}:
      +got = {V.is_value.down(fuel, 0n, hd, V.Whole{}, so) : Bool}
      two(fuel, 0n, hd, tl, V.Members{}, so, got, is_value_same(fuel, 0n, hd, V.Whole{}, so),
        is_value_same(fuel, 0n, tl, V.Members{}, got))
    case 1n+less Value.JNull{} V.Whole{}:
      and_true(so)
    case 1n+less Value.JNull{} V.Items{}:
      and_false(so)
    case 1n+less Value.JNull{} V.Members{}:
      and_false(so)
    case 1n+less Value.JBool{_} V.Whole{}:
      and_true(so)
    case 1n+less Value.JBool{_} V.Items{}:
      and_false(so)
    case 1n+less Value.JBool{_} V.Members{}:
      and_false(so)
    case 1n+less Value.JNum{_} V.Whole{}:
      {==}
    case 1n+less Value.JNum{_} V.Items{}:
      and_false(so)
    case 1n+less Value.JNum{_} V.Members{}:
      and_false(so)
    case 1n+less Value.JStr{_} V.Whole{}:
      and_true(so)
    case 1n+less Value.JStr{_} V.Items{}:
      and_false(so)
    case 1n+less Value.JStr{_} V.Members{}:
      and_false(so)
    case 1n+less Value.JArr{_} V.Items{}:
      and_false(so)
    case 1n+less Value.JArr{_} V.Members{}:
      and_false(so)
    case 1n+less Value.JObj{_} V.Items{}:
      and_false(so)
    case 1n+less Value.JObj{_} V.Members{}:
      and_false(so)
    case 1n+less Value.JNil{} V.Whole{}:
      and_false(so)
    case 1n+less Value.JNil{} V.Items{}:
      and_true(so)
    case 1n+less Value.JNil{} V.Members{}:
      and_true(so)
    case 1n+less Value.JCons{_, _} V.Whole{}:
      and_false(so)
    case 1n+less Value.JCons{+hd, +tl} V.Items{}:
      +got = {V.is_value.down(fuel, 1n+less, hd, V.Whole{}, so) : Bool}
      two(fuel, 1n+less, hd, tl, V.Items{}, so, got, is_value_same(fuel, 1n+less, hd, V.Whole{}, so),
        is_value_same(fuel, 1n+less, tl, V.Items{}, got))
    case 1n+less Value.JCons{_, _} V.Members{}:
      and_false(so)
    case 1n+less Value.JPair{_, _, _} V.Whole{}:
      and_false(so)
    case 1n+less Value.JPair{_, _, _} V.Items{}:
      and_false(so)
    case 1n+less Value.JPair{_, +hd, +tl} V.Members{}:
      +got = {V.is_value.down(fuel, 1n+less, hd, V.Whole{}, so) : Bool}
      two(fuel, 1n+less, hd, tl, V.Members{}, so, got, is_value_same(fuel, 1n+less, hd, V.Whole{}, so),
        is_value_same(fuel, 1n+less, tl, V.Members{}, got))
    case 1n+less Value.JSpan{_, _} V.Whole{}:
      and_true(so)
    case 1n+less Value.JSpan{_, _} V.Items{}:
      and_false(so)
    case 1n+less Value.JSpan{_, _} V.Members{}:
      and_false(so)
    case 1n+less Value.JBind{_, _, _, _} V.Whole{}:
      and_false(so)
    case 1n+less Value.JBind{_, _, _, _} V.Items{}:
      and_false(so)
    case 1n+less Value.JBind{_, _, +hd, +tl} V.Members{}:
      +got = {V.is_value.down(fuel, 1n+less, hd, V.Whole{}, so) : Bool}
      two(fuel, 1n+less, hd, tl, V.Members{}, so, got, is_value_same(fuel, 1n+less, hd, V.Whole{}, so),
        is_value_same(fuel, 1n+less, tl, V.Members{}, got))

# the walk from the start finds what `V.is_value` says
def is_value_whole(
  +json: Value.Json
) -> {V.is_value.deep(json) == V.is_value(json, V.Whole{}) : Bool}:
  is_value_same(V.is_value.fuel(json), 1000n, json, V.Whole{}, True{})
