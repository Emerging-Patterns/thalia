# What ezschema writes of a shape without `any()` and `object()` is a JSON value.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/number.bend as N
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/shape.bend as S
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/facts/bools.bend as Bools
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/flat.bend as Flat
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/facts/wrote.bend as Wrote
import ../../laws/OnlyJsonIsSent.bend as Laws
import ../../main.bend as T
import ../../src/route.bend as R
import ../../src/value.bend as V
import ./Answered.bend as Answered

# whether each of these is a JSON value
def each(values: List<&2, Value.Json>) -> Bool:
  match values:
    case Nil{}:
      True{}
    case Con{value, more}:
      Bool.and(V.is_value(value, V.Whole{}), each(more))

# --- numbers ---

# a number made by its text is a value, or null
law made:
  for +raw: String
  for +ok: Bool
  for +same: {Value.num.ok(raw) == ok : Bool}
  {V.is_value(Value.num.go(raw, ok), V.Whole{}) == True{} : Bool}

# by the cases of ok
def made(raw, ok, same):
  match ok:
    case True{}:
      same
    case False{}:
      {==}

# so is every one that ezjson makes
law number:
  for +raw: String
  {V.is_value(Json.num(raw), V.Whole{}) == True{} : Bool}

# from made
def number(raw):
  made(raw, Value.num.ok(raw), {==})

# --- chains ---

# a chain of values turned around onto another is one
law turned:
  for +cells: Value.Json
  for +onto: Value.Json
  for +one: {V.is_value(cells, V.Items{}) == True{} : Bool}
  for +two: {V.is_value(onto, V.Items{}) == True{} : Bool}
  {V.is_value(Value.reverse(cells, onto), V.Items{}) == True{} : Bool}

# along the chain: a member's cell is no part of an array
def turned(cells, onto, one, two):
  match cells:
    case Value.JCons{+head, +tail}:
      turned(tail, Value.JCons{head, onto},
        Bools.right(V.is_value(head, V.Whole{}), V.is_value(tail, V.Items{}),
          one),
        Bools.both(V.is_value(head, V.Whole{}), V.is_value(onto, V.Items{}),
          Bools.left(V.is_value(head, V.Whole{}), V.is_value(tail, V.Items{}),
            one), two))
    case Value.JPair{+key, +val, +tail}:
      Empty.absurd({V.is_value(Value.reverse(Value.JPair{key, val, tail}, onto),
        V.Items{}) == True{} : Bool},
        Bools.impossible(one))
    case Value.JBind{+src, +size, +val, +tail}:
      Empty.absurd({V.is_value(Value.reverse(Value.JBind{src, size, val, tail}, onto),
        V.Items{}) == True{} : Bool},
        Bools.impossible(one))
    case Value.JNull{}:
      two
    case Value.JBool{_}:
      two
    case Value.JNum{_}:
      two
    case Value.JStr{_}:
      two
    case Value.JArr{_}:
      two
    case Value.JObj{_}:
      two
    case Value.JNil{}:
      two
    case Value.JSpan{_, _}:
      two

# the cells of a list of values are a chain of them
law celled:
  for +values: List<&2, Value.Json>
  for +onto: Value.Json
  for +one: {each(values) == True{} : Bool}
  for +two: {V.is_value(onto, V.Items{}) == True{} : Bool}
  {V.is_value(Value.arr.go(values, onto), V.Items{}) == True{} : Bool}

# along the list
def celled(values, onto, one, two):
  match values:
    case Nil{}:
      two
    case Con{+value, +more}:
      celled(more, Value.JCons{value, onto},
        Bools.right(V.is_value(value, V.Whole{}), each(more), one),
        Bools.both(V.is_value(value, V.Whole{}), V.is_value(onto, V.Items{}),
          Bools.left(V.is_value(value, V.Whole{}), each(more), one), two))

# so an array of values is one
law array:
  for +values: List<&2, Value.Json>
  for +all: {each(values) == True{} : Bool}
  {V.is_value(Json.arr(values), V.Whole{}) == True{} : Bool}

# from celled and turned
def array(values, all):
  turned(Value.arr.go(values, Value.JNil{}), Value.JNil{},
    celled(values, Value.JNil{}, all, {==}), {==})

# --- what a shape writes ---

# the one value of a list of values is one
law first:
  for +values: List<&2, Value.Json>
  for +all: {each(values) == True{} : Bool}
  {V.is_value(S.head(values), V.Whole{}) == True{} : Bool}

# by the cases of the list
def first(values, all):
  match values:
    case Nil{}:
      {==}
    case Con{+value, +more}:
      Bools.left(V.is_value(value, V.Whole{}), each(more), all)

# a value before values is values
law before:
  for +value: Value.Json
  for +more: List<&2, Value.Json>
  for +one: {V.is_value(value, V.Whole{}) == True{} : Bool}
  for +two: {each(more) == True{} : Bool}
  {each(value <> more) == True{} : Bool}

# from both
def before(value, more, one, two):
  Bools.both(V.is_value(value, V.Whole{}), each(more), one, two)

# one more member leaves an object a value
law member:
  for +name: String
  for +values: List<&2, Value.Json>
  for +obj: Value.Json
  for +one: {each(values) == True{} : Bool}
  for +two: {V.is_value(obj, V.Whole{}) == True{} : Bool}
  {V.is_value(S.put(name, values, obj), V.Whole{}) == True{} : Bool}

# by the cases of what there is, and of where it goes
def member(name, values, obj, one, two):
  match values obj:
    case Con{+value, +more} Value.JObj{+members}:
      Bools.both(V.is_value(value, V.Whole{}), V.is_value(members, V.Members{}),
        Bools.left(V.is_value(value, V.Whole{}), each(more), one), two)
    case Nil{} obj:
      two
    case Con{_, _} Value.JNull{}:
      two
    case Con{_, _} Value.JBool{_}:
      two
    case Con{_, _} Value.JNum{_}:
      two
    case Con{_, _} Value.JStr{_}:
      two
    case Con{_, _} Value.JArr{_}:
      two
    case Con{_, _} Value.JNil{}:
      two
    case Con{_, _} Value.JCons{_, _}:
      two
    case Con{_, _} Value.JPair{_, _, _}:
      two
    case Con{_, _} Value.JSpan{_, _}:
      two
    case Con{_, _} Value.JBind{_, _, _, _}:
      two

# the members of an object made of names and values that are values are values
law paired:
  for +names: List<&2, String>
  for +values: List<&2, Value.Json>
  for +all: {each(values) == True{} : Bool}
  {V.is_value(S.paired(names, values), V.Members{}) == True{} : Bool}

# along the two lists
def paired(names, values, all):
  match names values:
    case Con{+name, +more} Con{+value, +others}:
      Bools.both(V.is_value(value, V.Whole{}), V.is_value(S.paired(more, others), V.Members{}),
        Bools.left(V.is_value(value, V.Whole{}), each(others), all),
        paired(more, others, Bools.right(V.is_value(value, V.Whole{}), each(others), all)))
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}

# every value of a shape without `any()` and `object()` is written as one
law written:
  for +shape: S.Shape
  for +values: List<&2, S.Of(shape)>
  for +plain: {V.loose(shape) == False{} : Bool}
  {each(S.write(shape, values)) == True{} : Bool}

# as `write` goes
def written(shape, values, plain):
  match shape values:
    case _ Nil{}:
      {==}
    case S.Str{} Con{+value, +more}:
      written(S.Str{}, more, plain)
    case S.One{+names} Con{+value, +more}:
      written(S.One{names}, more, plain)
    case S.Formed{+form} Con{+value, +more}:
      written(S.Formed{form}, more, plain)
    case S.Whole{+low, +high} Con{+value, +more}:
      before(Json.num(N.digits(value)), S.write(S.Whole{low, high}, more),
        number(N.digits(value)), written(S.Whole{low, high}, more, plain))
    case S.Signed{+low, +high} Con{+value, +more}:
      before(Json.num(N.show(value)), S.write(S.Signed{low, high}, more),
        number(N.show(value)), written(S.Signed{low, high}, more, plain))
    case S.Dec{} Con{S.Decimal{+digits}, +more}:
      before(Json.num(digits), S.write(S.Dec{}, more), number(digits),
        written(S.Dec{}, more, plain))
    case S.Flag{} Con{+value, +more}:
      written(S.Flag{}, more, plain)
    case S.Obj{} Con{+value, +more}:
      Empty.absurd({each(S.write(S.Obj{}, value <> more)) == True{} : Bool},
        Bools.absurd(plain))
    case S.Any{} Con{+value, +more}:
      Empty.absurd({each(S.write(S.Any{}, value <> more)) == True{} : Bool},
        Bools.absurd(plain))
    case S.Many{+of} Con{+value, +more}:
      before(Json.arr(S.write(of, value)), S.write(S.Many{of}, more),
        array(S.write(of, value), written(of, value, plain)),
        written(S.Many{of}, more, plain))
    case S.Opt{+of} Con{+value, +more}:
      before(S.head(S.write(of, S.some(S.Of(of), value))),
        S.write(S.Opt{of}, more),
        first(S.write(of, S.some(S.Of(of), value)),
          written(of, S.some(S.Of(of), value), plain)),
        written(S.Opt{of}, more, plain))
    case S.Named{+name, +of} Con{+value, +more}:
      before(S.head(S.write(of, [value])), S.write(S.Named{name, of}, more),
        first(S.write(of, [value]), written(of, [value], plain)),
        written(S.Named{name, of}, more, plain))
    case S.Strict{+of} Con{+value, +more}:
      before(S.head(S.write(of, [value])), S.write(S.Strict{of}, more),
        first(S.write(of, [value]), written(of, [value], plain)),
        written(S.Strict{of}, more, plain))
    case S.Dict{+of} Con{+value, +more}:
      before(Value.JObj{S.paired(S.keys(S.Of(of), value), S.write(of, S.items(S.Of(of), value)))},
        S.write(S.Dict{of}, more),
        paired(S.keys(S.Of(of), value), S.write(of, S.items(S.Of(of), value)),
          written(of, S.items(S.Of(of), value), plain)),
        written(S.Dict{of}, more, plain))
    case S.End{} Con{+value, +more}:
      written(S.End{}, more, plain)
    case S.Row{+name, +says, +presence, +of, +rest} Con{(+value, +others), +more}:
      +inner = {Bools.neither_left(V.loose(of), V.loose(rest), plain)
        : {V.loose(of) == False{} : Bool}}
      +after = {Bools.neither_right(V.loose(of), V.loose(rest), plain)
        : {V.loose(rest) == False{} : Bool}}
      before(S.put(name, S.write(of, S.held(presence, S.Of(of), value)),
          S.head(S.write(rest, [others]))),
        S.write(S.Row{name, says, presence, of, rest}, more),
        member(name, S.write(of, S.held(presence, S.Of(of), value)),
          S.head(S.write(rest, [others])),
          written(of, S.held(presence, S.Of(of), value), inner),
          first(S.write(rest, [others]), written(rest, [others], after))),
        written(S.Row{name, says, presence, of, rest}, more, plain))

# an answer whose JSON is none is refused, whether or not its shape is one that
# has to be looked at: of the others there is no such answer
law refused:
  for +status: U32
  for +answer: S.Shape
  for +value: S.Of(answer)
  for +open: Bool
  for +same: {V.loose(answer) == open : Bool}
  for +none: {V.is_value(S.json(answer, value), V.Whole{}) == False{} : Bool}
  {T.said(status, answer, T.Ok{value}) == Laws.refused() : R.Said}

# by the cases of open
def refused(status, answer, value, open, same, none):
  match open:
    case True{}:
      %Equal.sym(Value.Json, Flat.json(answer, value), S.json(answer, value), Wrote.json_same(answer, value)) :
        {T.judged(V.fit(V.loose(answer), _), status, answer, _) == Laws.refused() : R.Said}
      %Equal.sym(Bool, V.loose(answer), True{}, same) :
        {T.judged(V.fit(_, S.json(answer, value)), status, answer,
          S.json(answer, value)) == Laws.refused() : R.Said}
      %Equal.sym(Bool, V.is_value.loop(S.json(answer, value), V.Whole{}, True{}),
          V.is_value(S.json(answer, value), V.Whole{}),
            Answered.is_value_same(S.json(answer, value), V.Whole{}, True{})) :
        {T.judged(_, status, answer, S.json(answer, value)) == Laws.refused() : R.Said}
      %Equal.sym(Bool, V.is_value(S.json(answer, value), V.Whole{}), False{},
        none) : {T.judged(_, status, answer, S.json(answer, value))
        == Laws.refused() : R.Said}
      {==}
    case False{}:
      Empty.absurd({T.said(status, answer, T.Ok{value}) == Laws.refused()
        : R.Said}, Bools.absurd(Equal.trans(Bool, True{},
          V.is_value(S.json(answer, value), V.Whole{}), False{},
          Equal.sym(Bool, V.is_value(S.json(answer, value), V.Whole{}),
            True{}, first(S.write(answer, [value]),
              written(answer, [value], same))), none)))
