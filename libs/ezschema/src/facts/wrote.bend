# The loop of flat.bend writes what `write` does.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../shape.bend as S
import ../number.bend as N
import ../flat.bend as Flat

# `Flat.names` is `S.keys`
law names_same:
  for -A: Data
  for +members: List<&2, S.Named.value(A)>
  for +done: List<&2, String>
  {Flat.names(A, members, done) == List.reverse.go(&2, String, done, S.keys(A, members)) : List<&2, String>}

# by the members
def names_same(A, members, done):
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{+name, _}, +more}:
      names_same(A, more, name <> done)

# `Flat.values` is `S.items`
law items_same:
  for -A: Data
  for +members: List<&2, S.Named.value(A)>
  for +done: List<&2, A>
  {Flat.values(A, members, done) == List.reverse.go(&2, A, done, S.items(A, members)) : List<&2, A>}

# by the members
def items_same(A, members, done):
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{_, +value}, +more}:
      items_same(A, more, value <> done)

# the pairs made so far, and then the rest of them
law pairs_same:
  for +names: List<&2, String>
  for +values: List<&2, Value.Json>
  for +done: List<&2, Sigma<&2, &2, String, _ => Value.Json>>
  {Flat.members(Flat.pairs(names, values, done), Value.JNil{}) == Flat.members(done, S.paired(names, values))
    : Value.Json}

# by the names and the values
def pairs_same(names, values, done):
  match names values:
    case Con{+name, +more} Con{+value, +others}:
      pairs_same(more, others, (name, value) <> done)
    case Con{_, _} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Nil{} Nil{}:
      {==}

# the members of a map's value, as written by the loops
law dict_same:
  for +of: S.Shape
  for +value: List<&2, S.Named.value(S.Of(of))>
  for +written: List<&2, Value.Json>
  for +same: {written == S.write(of, S.items(S.Of(of), value)) : List<&2, Value.Json>}
  {Value.JObj{Flat.paired(Flat.names(S.Of(of), value, Nil{}), written)}
    == Value.JObj{S.paired(S.keys(S.Of(of), value), S.write(of, S.items(S.Of(of), value)))} : Value.Json}

# by `names_same` and `pairs_same`
def dict_same(of, value, written, same):
  +keys = {S.keys(S.Of(of), value) : List<&2, String>}
  +inner = {S.write(of, S.items(S.Of(of), value)) : List<&2, Value.Json>}
  %Equal.sym(List<&2, String>, Flat.names(S.Of(of), value, Nil{}), keys, names_same(S.Of(of), value, Nil{}))
    : {Value.JObj{Flat.paired(_, written)} == Value.JObj{S.paired(keys, inner)} : Value.Json}
  %Equal.sym(List<&2, Value.Json>, written, inner, same)
    : {Value.JObj{Flat.paired(keys, _)} == Value.JObj{S.paired(keys, inner)} : Value.Json}
  Equal.cong(Value.Json, Value.Json, x => Value.JObj{x}, Flat.paired(keys, inner), S.paired(keys, inner),
    pairs_same(keys, inner, Nil{}))

# one value, then the others, is how `write` writes a list
law write_cons:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +more: List<&2, S.Of(shape)>
  {S.write(shape, value <> more) == S.head(S.write(shape, [value])) <> S.write(shape, more)
    : List<&2, Value.Json>}

# by the shape, one case for each as `write` has them
def write_cons(shape, value, more):
  match shape value:
    case S.Str{} _:
      {==}
    case S.One{_} _:
      {==}
    case S.Formed{_} _:
      {==}
    case S.Whole{_, _} _:
      {==}
    case S.Signed{_, _} _:
      {==}
    case S.Dec{} S.Decimal{_}:
      {==}
    case S.Flag{} _:
      {==}
    case S.Obj{} _:
      {==}
    case S.Any{} _:
      {==}
    case S.Many{_} _:
      {==}
    case S.Opt{_} _:
      {==}
    case S.Named{_, _} _:
      {==}
    case S.Strict{_} _:
      {==}
    case S.Dict{_} _:
      {==}
    case S.End{} _:
      {==}
    case S.Row{_, _, _, _, _} Tuple{_, _}:
      {==}

# `Flat.member` is `S.put` of one value
law member_same:
  for +name: String
  for +value: Value.Json
  for +obj: Value.Json
  {Flat.member(name, value, obj) == S.put(name, [value], obj) : Value.Json}

# by the object
def member_same(name, value, obj):
  match obj:
    case Value.JObj{_}:
      {==}
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# `write` writes nothing for no values
law write_none:
  for +shape: S.Shape
  {S.write(shape, Nil{}) == Nil{} : List<&2, Value.Json>}

# by the shape
def write_none(shape):
  match shape:
    case S.Str{}:
      {==}
    case S.One{_}:
      {==}
    case S.Formed{_}:
      {==}
    case S.Whole{_, _}:
      {==}
    case S.Signed{_, _}:
      {==}
    case S.Dec{}:
      {==}
    case S.Flag{}:
      {==}
    case S.Obj{}:
      {==}
    case S.Any{}:
      {==}
    case S.Many{_}:
      {==}
    case S.Opt{_}:
      {==}
    case S.Named{_, _}:
      {==}
    case S.Strict{_}:
      {==}
    case S.Dict{_}:
      {==}
    case S.End{}:
      {==}
    case S.Row{_, _, _, _, _}:
      {==}

# `S.put` of no value leaves the object as it is
law put_none:
  for +name: String
  for +obj: Value.Json
  {obj == S.put(name, Nil{}, obj) : Value.Json}

# by the object
def put_none(name, obj):
  match obj:
    case Value.JObj{_}:
      {==}
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# only the first of the values is put
law put_first_only:
  for +name: String
  for +value: Value.Json
  for +more: List<&2, Value.Json>
  for +obj: Value.Json
  {S.put(name, [value], obj) == S.put(name, value <> more, obj) : Value.Json}

# by the object
def put_first_only(name, value, more, obj):
  match obj:
    case Value.JObj{_}:
      {==}
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# a field that was given no value: the rest of the record
law row_none:
  for +name: String
  for +of: S.Shape
  for +got: Value.Json
  for +tail: Value.Json
  for +same: {got == tail : Value.Json}
  {got == S.put(name, S.write(of, Nil{}), tail) : Value.Json}

# by `write_none` and `put_none`
def row_none(name, of, got, tail, same):
  %Equal.sym(List<&2, Value.Json>, S.write(of, Nil{}), Nil{}, write_none(of))
    : {got == S.put(name, _, tail) : Value.Json}
  Equal.trans(Value.Json, got, tail, S.put(name, Nil{}, tail), same, put_none(name, tail))

# a field that was given a value: its member before the rest of the record
law row_some:
  for +name: String
  for +of: S.Shape
  for +value: S.Of(of)
  for +got: Value.Json
  for +more: Value.Json
  for +tail: Value.Json
  for +one: {got == S.head(S.write(of, [value])) : Value.Json}
  for +rest: {more == tail : Value.Json}
  {Flat.member(name, got, more) == S.put(name, S.write(of, [value]), tail) : Value.Json}

# by `member_same` and `write_cons`
def row_some(name, of, value, got, more, tail, one, rest):
  +head = {S.head(S.write(of, [value])) : Value.Json}
  %Equal.sym(List<&2, Value.Json>, S.write(of, [value]), head <> S.write(of, Nil{}), write_cons(of, value, Nil{}))
    : {Flat.member(name, got, more) == S.put(name, _, tail) : Value.Json}
  %one : {Flat.member(name, got, more) == S.put(name, _ <> S.write(of, Nil{}), tail) : Value.Json}
  %rest : {Flat.member(name, got, more) == S.put(name, got <> S.write(of, Nil{}), _) : Value.Json}
  Equal.trans(Value.Json, Flat.member(name, got, more), S.put(name, [got], more),
    S.put(name, got <> S.write(of, Nil{}), more), member_same(name, got, more),
    put_first_only(name, got, S.write(of, Nil{}), more))

# one value written otherwise, the same, and then the rest
def via(
  +done: List<&2, Value.Json>,
  +out: List<&2, Value.Json>,
  +got: Value.Json,
  +one: Value.Json,
  +more: List<&2, Value.Json>,
  next: {out == List.reverse.go(&2, Value.Json, done, got <> more) : List<&2, Value.Json>},
  same: {got == one : Value.Json}
) -> {out == List.reverse.go(&2, Value.Json, done, one <> more) : List<&2, Value.Json>}:
  Equal.trans(List<&2, Value.Json>, out, List.reverse.go(&2, Value.Json, done, got <> more),
    List.reverse.go(&2, Value.Json, done, one <> more), next,
    Equal.cong(Value.Json, List<&2, Value.Json>, x => List.reverse.go(&2, Value.Json, done, x <> more), got, one,
      same))

# what `Flat.put` is to write: the value `S.write` has for one, the values after
# those done for a list of them. Lists of lists are not asked for
def put.spec(
  +shape: S.Shape,
  +lists: Nat,
  value: Flat.Listed(lists, S.Of(shape)),
  done: Flat.Sofar(lists)
) -> Flat.Written(lists):
  match lists:
    case 0n:
      S.head(S.write(shape, [value]))
    case 1n+0n:
      List.reverse.go(&2, Value.Json, done, S.write(shape, value))
    case 1n+1n+inner:
      Flat.put(shape, 1n+1n+inner, value, done)

# the writer writes that
law put_same:
  for +shape: S.Shape
  for +lists: Nat
  for +value: Flat.Listed(lists, S.Of(shape))
  for +done: Flat.Sofar(lists)
  {Flat.put(shape, lists, value, done) == put.spec(shape, lists, value, done) : Flat.Written(lists)}

# by the shape, one case for each as `put` has them
def put_same(shape, lists, value, done):
  match shape lists value:
    case shape 1n+1n+inner value:
      {==}
    case shape 1n+0n Nil{}:
      %Equal.sym(List<&2, Value.Json>, S.write(shape, Nil{}), Nil{}, write_none(shape))
        : {Flat.put(shape, 1n, Nil{}, done) == List.reverse.go(&2, Value.Json, done, _) : List<&2, Value.Json>}
      {==}
    case S.Str{} 1n+0n Con{+value, +more}:
      put_same(S.Str{}, 1n, more, Json.str(value) <> done)
    case S.One{+names} 1n+0n Con{+value, +more}:
      put_same(S.One{names}, 1n, more, Json.str(value) <> done)
    case S.Formed{+form} 1n+0n Con{+value, +more}:
      put_same(S.Formed{form}, 1n, more, Json.str(value) <> done)
    case S.Whole{+low, +high} 1n+0n Con{+value, +more}:
      put_same(S.Whole{low, high}, 1n, more, Json.num(N.digits(value)) <> done)
    case S.Signed{+low, +high} 1n+0n Con{+value, +more}:
      put_same(S.Signed{low, high}, 1n, more, Json.num(N.show(value)) <> done)
    case S.Dec{} 1n+0n Con{S.Decimal{+digits}, +more}:
      put_same(S.Dec{}, 1n, more, Json.num(digits) <> done)
    case S.Flag{} 1n+0n Con{+value, +more}:
      put_same(S.Flag{}, 1n, more, Json.bool(value) <> done)
    case S.Obj{} 1n+0n Con{+value, +more}:
      put_same(S.Obj{}, 1n, more, value <> done)
    case S.Any{} 1n+0n Con{+value, +more}:
      put_same(S.Any{}, 1n, more, value <> done)
    case +shape 1n+0n Con{+value, +more}:
      +got = {Flat.put(shape, 0n, value, Unit{}) : Value.Json}
      +one = {S.head(S.write(shape, [value])) : Value.Json}
      +others = {S.write(shape, more) : List<&2, Value.Json>}
      %Equal.sym(List<&2, Value.Json>, S.write(shape, value <> more), one <> others, write_cons(shape, value, more))
        : {Flat.put(shape, 1n, value <> more, done) == List.reverse.go(&2, Value.Json, done, _)
          : List<&2, Value.Json>}
      via(done, Flat.put(shape, 1n, value <> more, done), got, one, others,
        put_same(shape, 1n, more, got <> done),
        put_same(shape, 0n, value, Unit{}))
    case S.Str{} 0n value:
      {==}
    case S.One{_} 0n value:
      {==}
    case S.Formed{_} 0n value:
      {==}
    case S.Whole{_, _} 0n value:
      {==}
    case S.Signed{_, _} 0n value:
      {==}
    case S.Dec{} 0n S.Decimal{_}:
      {==}
    case S.Flag{} 0n value:
      {==}
    case S.Obj{} 0n value:
      {==}
    case S.Any{} 0n value:
      {==}
    case S.Many{+of} 0n +value:
      Equal.cong(List<&2, Value.Json>, Value.Json, x => Json.arr(x), Flat.put(of, 1n, value, Nil{}),
        S.write(of, value), put_same(of, 1n, value, Nil{}))
    case S.Opt{+of} 0n None{}:
      %Equal.sym(List<&2, Value.Json>, S.write(of, Nil{}), Nil{}, write_none(of))
        : {Json.null() == S.head(_) : Value.Json}
      {==}
    case S.Opt{+of} 0n Some{+value}:
      put_same(of, 0n, value, Unit{})
    case S.Named{_, +of} 0n +value:
      put_same(of, 0n, value, Unit{})
    case S.Strict{+of} 0n +value:
      put_same(of, 0n, value, Unit{})
    case S.Dict{+of} 0n +value:
      +values = {Flat.values(S.Of(of), value, Nil{}) : List<&2, S.Of(of)>}
      +items = {S.items(S.Of(of), value) : List<&2, S.Of(of)>}
      +written = {Flat.put(of, 1n, values, Nil{}) : List<&2, Value.Json>}
      +same = {%items_same(S.Of(of), value, Nil{})
          : {written == S.write(of, _) : List<&2, Value.Json>}
        put_same(of, 1n, values, Nil{}) : {written == S.write(of, items) : List<&2, Value.Json>}}
      dict_same(of, value, written, same)
    case S.End{} 0n _:
      {==}
    case S.Row{+name, _, S.Needed{}, +of, +rest} 0n Tuple{+value, +others}:
      row_some(name, of, value, Flat.put(of, 0n, value, Unit{}), Flat.put(rest, 0n, others, Unit{}),
        S.head(S.write(rest, [others])), put_same(of, 0n, value, Unit{}), put_same(rest, 0n, others, Unit{}))
    case S.Row{+name, _, S.Or{_}, +of, +rest} 0n Tuple{+value, +others}:
      row_some(name, of, value, Flat.put(of, 0n, value, Unit{}), Flat.put(rest, 0n, others, Unit{}),
        S.head(S.write(rest, [others])), put_same(of, 0n, value, Unit{}), put_same(rest, 0n, others, Unit{}))
    case S.Row{+name, _, S.Optional{}, +of, +rest} 0n Tuple{None{}, +others}:
      row_none(name, of, Flat.put(rest, 0n, others, Unit{}), S.head(S.write(rest, [others])),
        put_same(rest, 0n, others, Unit{}))
    case S.Row{+name, _, S.Optional{}, +of, +rest} 0n Tuple{Some{+value}, +others}:
      row_some(name, of, value, Flat.put(of, 0n, value, Unit{}), Flat.put(rest, 0n, others, Unit{}),
        S.head(S.write(rest, [others])), put_same(of, 0n, value, Unit{}), put_same(rest, 0n, others, Unit{}))
    case S.Row{+name, _, S.Omittable{}, +of, +rest} 0n Tuple{None{}, +others}:
      row_none(name, of, Flat.put(rest, 0n, others, Unit{}), S.head(S.write(rest, [others])),
        put_same(rest, 0n, others, Unit{}))
    case S.Row{+name, _, S.Omittable{}, +of, +rest} 0n Tuple{Some{+value}, +others}:
      row_some(name, of, value, Flat.put(of, 0n, value, Unit{}), Flat.put(rest, 0n, others, Unit{}),
        S.head(S.write(rest, [others])), put_same(of, 0n, value, Unit{}), put_same(rest, 0n, others, Unit{}))

# `Flat.json` is `S.json`
law json_same:
  for +shape: S.Shape
  for +value: S.Of(shape)
  {Flat.json(shape, value) == S.json(shape, value) : Value.Json}

# by `put_same`
def json_same(shape, value):
  put_same(shape, 0n, value, Unit{})
