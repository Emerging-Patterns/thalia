# The loop of flat.bend writes what `write` does.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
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

# the loop writes what `write` does after what was written
law wrote_same:
  for +shape: S.Shape
  for +left: List<&2, S.Of(shape)>
  for +done: List<&2, Value.Json>
  {Flat.wrote(shape, left, done) == List.reverse.go(&2, Value.Json, done, S.write(shape, left))
    : List<&2, Value.Json>}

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

# by the shape, one case for each as `write` has them
def wrote_same(shape, left, done):
  match shape left:
    case S.Str{} Nil{}:
      {==}
    case S.One{_} Nil{}:
      {==}
    case S.Formed{_} Nil{}:
      {==}
    case S.Whole{_, _} Nil{}:
      {==}
    case S.Signed{_, _} Nil{}:
      {==}
    case S.Dec{} Nil{}:
      {==}
    case S.Flag{} Nil{}:
      {==}
    case S.Obj{} Nil{}:
      {==}
    case S.Any{} Nil{}:
      {==}
    case S.Many{_} Nil{}:
      {==}
    case S.Opt{_} Nil{}:
      {==}
    case S.Named{_, _} Nil{}:
      {==}
    case S.Strict{_} Nil{}:
      {==}
    case S.Dict{_} Nil{}:
      {==}
    case S.End{} Nil{}:
      {==}
    case S.Row{_, _, _, _, _} Nil{}:
      {==}
    case S.Str{} Con{+value, +more}:
      wrote_same(S.Str{}, more, Json.str(value) <> done)
    case S.One{+names} Con{+value, +more}:
      wrote_same(S.One{names}, more, Json.str(value) <> done)
    case S.Formed{+form} Con{+value, +more}:
      wrote_same(S.Formed{form}, more, Json.str(value) <> done)
    case S.Whole{+low, +high} Con{+value, +more}:
      wrote_same(S.Whole{low, high}, more, Json.num(N.digits(value)) <> done)
    case S.Signed{+low, +high} Con{+value, +more}:
      wrote_same(S.Signed{low, high}, more, Json.num(N.show(value)) <> done)
    case S.Dec{} Con{S.Decimal{+digits}, +more}:
      wrote_same(S.Dec{}, more, Json.num(digits) <> done)
    case S.Flag{} Con{+value, +more}:
      wrote_same(S.Flag{}, more, Json.bool(value) <> done)
    case S.Obj{} Con{+value, +more}:
      wrote_same(S.Obj{}, more, value <> done)
    case S.Any{} Con{+value, +more}:
      wrote_same(S.Any{}, more, value <> done)
    case S.End{} Con{_, +more}:
      wrote_same(S.End{}, more, Json.obj(Nil{}) <> done)
    case S.Many{+of} Con{+value, +more}:
      +got = {Json.arr(Flat.wrote(of, value, Nil{})) : Value.Json}
      via(done, Flat.wrote(S.Many{of}, more, got <> done), got, Json.arr(S.write(of, value)),
        S.write(S.Many{of}, more),
        wrote_same(S.Many{of}, more, got <> done),
        Equal.cong(List<&2, Value.Json>, Value.Json, x => Json.arr(x), Flat.wrote(of, value, Nil{}),
          S.write(of, value),
          wrote_same(of, value, Nil{})))
    case S.Opt{+of} Con{+value, +more}:
      +got = {S.head(Flat.wrote(of, S.some(S.Of(of), value), Nil{})) : Value.Json}
      via(done, Flat.wrote(S.Opt{of}, more, got <> done), got, S.head(S.write(of, S.some(S.Of(of), value))),
        S.write(S.Opt{of}, more),
        wrote_same(S.Opt{of}, more, got <> done),
        Equal.cong(List<&2, Value.Json>, Value.Json, x => S.head(x), Flat.wrote(of, S.some(S.Of(of), value), Nil{}),
          S.write(of, S.some(S.Of(of), value)),
          wrote_same(of, S.some(S.Of(of), value), Nil{})))
    case S.Named{+name, +of} Con{+value, +more}:
      +got = {S.head(Flat.wrote(of, [value], Nil{})) : Value.Json}
      via(done, Flat.wrote(S.Named{name, of}, more, got <> done), got, S.head(S.write(of, [value])),
        S.write(S.Named{name, of}, more),
        wrote_same(S.Named{name, of}, more, got <> done),
        Equal.cong(List<&2, Value.Json>, Value.Json, x => S.head(x), Flat.wrote(of, [value], Nil{}),
          S.write(of, [value]),
          wrote_same(of, [value], Nil{})))
    case S.Strict{+of} Con{+value, +more}:
      +got = {S.head(Flat.wrote(of, [value], Nil{})) : Value.Json}
      via(done, Flat.wrote(S.Strict{of}, more, got <> done), got, S.head(S.write(of, [value])),
        S.write(S.Strict{of}, more),
        wrote_same(S.Strict{of}, more, got <> done),
        Equal.cong(List<&2, Value.Json>, Value.Json, x => S.head(x), Flat.wrote(of, [value], Nil{}),
          S.write(of, [value]),
          wrote_same(of, [value], Nil{})))
    case S.Dict{+of} Con{+value, +more}:
      +values = {Flat.values(S.Of(of), value, Nil{}) : List<&2, S.Of(of)>}
      +items = {S.items(S.Of(of), value) : List<&2, S.Of(of)>}
      +written = {Flat.wrote(of, values, Nil{}) : List<&2, Value.Json>}
      +got = {Value.JObj{Flat.paired(Flat.names(S.Of(of), value, Nil{}), written)} : Value.Json}
      +same = {%items_same(S.Of(of), value, Nil{})
          : {written == S.write(of, _) : List<&2, Value.Json>}
        wrote_same(of, values, Nil{}) : {written == S.write(of, items) : List<&2, Value.Json>}}
      via(done, Flat.wrote(S.Dict{of}, more, got <> done), got,
        Value.JObj{S.paired(S.keys(S.Of(of), value), S.write(of, items))}, S.write(S.Dict{of}, more),
        wrote_same(S.Dict{of}, more, got <> done),
        dict_same(of, value, written, same))
    case S.Row{+name, +says, +presence, +of, +rest} Con{Tuple{+value, +others}, +more}:
      +row = {S.Row{name, says, presence, of, rest} : S.Shape}
      +held = {S.held(presence, S.Of(of), value) : List<&2, S.Of(of)>}
      +field = {Flat.wrote(of, held, Nil{}) : List<&2, Value.Json>}
      +tail = {Flat.wrote(rest, [others], Nil{}) : List<&2, Value.Json>}
      +got = {S.put(name, field, S.head(tail)) : Value.Json}
      +middle = {S.put(name, S.write(of, held), S.head(tail)) : Value.Json}
      +one = {S.put(name, S.write(of, held), S.head(S.write(rest, [others]))) : Value.Json}
      via(done, Flat.wrote(row, more, got <> done), got, one, S.write(row, more),
        wrote_same(row, more, got <> done),
        Equal.trans(Value.Json, got, middle, one,
          Equal.cong(List<&2, Value.Json>, Value.Json, x => S.put(name, x, S.head(tail)), field, S.write(of, held),
            wrote_same(of, held, Nil{})),
          Equal.cong(List<&2, Value.Json>, Value.Json, x => S.put(name, S.write(of, held), S.head(x)), tail,
            S.write(rest, [others]), wrote_same(rest, [others], Nil{}))))

# `Flat.json` is `S.json`
law json_same:
  for +shape: S.Shape
  for +value: S.Of(shape)
  {Flat.json(shape, value) == S.json(shape, value) : Value.Json}

# by `wrote_same`
def json_same(shape, value):
  Equal.cong(List<&2, Value.Json>, Value.Json, x => S.head(x), Flat.wrote(shape, [value], Nil{}),
    S.write(shape, [value]), wrote_same(shape, [value], Nil{}))
