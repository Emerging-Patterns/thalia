# The loops of flat.bend read and tell what the readers of check.bend do.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../shape.bend as S
import ../check.bend as Check
import ../number.bend as N
import ../declared.bend as Declared
import ../dict.bend as Dict
import ../flat.bend as Flat

# --- lists ---

# turning what was turned onto a list puts the first back in front
law twice_round:
  for -A: Data
  for +one: List<&2, A>
  for +done: List<&2, A>
  for +two: List<&2, A>
  {List.reverse.go(&2, A, List.reverse.go(&2, A, one, done), two)
    == List.reverse.go(&2, A, done, List.append(&2, A, one, two)) : List<&2, A>}

# by the first list
def twice_round(A, one, done, two):
  match one:
    case Nil{}:
      {==}
    case Con{+head, +tail}:
      twice_round(A, tail, head <> done, two)

# `Flat.append` is `List.append`
law append_same:
  for -A: Data
  for +one: List<&2, A>
  for +two: List<&2, A>
  {Flat.append(A, one, two) == List.append(&2, A, one, two) : List<&2, A>}

# by `twice_round`
def append_same(A, one, two):
  twice_round(A, one, Nil{}, two)

# nothing after a list adds nothing
law append_none:
  for -A: Data
  for +one: List<&2, A>
  {List.append(&2, A, one, Nil{}) == one : List<&2, A>}

# by the list
def append_none(A, one):
  match one:
    case Nil{}:
      {==}
    case Con{+head, +tail}:
      Equal.cong(List<&2, A>, List<&2, A>, x => head <> x, List.append(&2, A, tail, Nil{}), tail, append_none(A, tail))

# a list turned round twice is itself
law turned_twice:
  for -A: Data
  for +one: List<&2, A>
  {List.reverse.go(&2, A, List.reverse.go(&2, A, one, Nil{}), Nil{}) == one : List<&2, A>}

# by `twice_round` and `append_none`
def turned_twice(A, one):
  Equal.trans(List<&2, A>, List.reverse.go(&2, A, List.reverse.go(&2, A, one, Nil{}), Nil{}),
    List.append(&2, A, one, Nil{}), one, twice_round(A, one, Nil{}, Nil{}), append_none(A, one))

# --- what was read so far ---

# what is read after what was read, which is the last first
def join(  # noqa: L001 only proofs read it
  -A: Data,
  done: Check.Read<List<&2, A>>,
  got: Check.Read<List<&2, A>>
) -> Check.Read<List<&2, A>>:
  match done got:
    case Check.Good{before} Check.Good{values}:
      Check.Good{List.reverse.go(&2, A, before, values)}
    case Check.Good{_} Check.Wrong{errors}:
      Check.Wrong{errors}
    case Check.Wrong{sofar} Check.Good{_}:
      Check.Wrong{List.reverse(&2, Value.Json, sofar)}
    case Check.Wrong{sofar} Check.Wrong{errors}:
      Check.Wrong{List.reverse.go(&2, Value.Json, sofar, errors)}

# after nothing, what is read is what is read
law join_none:
  for -A: Data
  for +got: Check.Read<List<&2, A>>
  {join(A, Check.Good{Nil{}}, got) == got : Check.Read<List<&2, A>>}

# by what was read
def join_none(A, got):
  match got:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

# nothing read after what was read finishes it
law join_end:
  for -A: Data
  for +done: Check.Read<List<&2, A>>
  {Flat.finished(A, done) == join(A, done, Check.Good{Nil{}}) : Check.Read<List<&2, A>>}

# by what was read before
def join_end(A, done):
  match done:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

# one value pushed is one value put before the rest
law step:
  for -A: Data
  for +done: Check.Read<List<&2, A>>
  for +one: Check.Read<A>
  for +more: Check.Read<List<&2, A>>
  {join(A, Flat.pushed(A, one, done), more) == join(A, done, Check.cons(A, one, more))
    : Check.Read<List<&2, A>>}

# by the cases of all three
def step(A, done, one, more):
  match done one more:
    case Check.Good{_} Check.Good{_} Check.Good{_}:
      {==}
    case Check.Good{_} Check.Good{_} Check.Wrong{_}:
      {==}
    case Check.Good{_} Check.Wrong{+errors} Check.Good{_}:
      Equal.cong(List<&2, Value.Json>, Check.Read<List<&2, A>>, x => Check.Wrong{x},
        List.reverse.go(&2, Value.Json, List.reverse.go(&2, Value.Json, errors, Nil{}), Nil{}), errors,
        turned_twice(Value.Json, errors))
    case Check.Good{_} Check.Wrong{+errors} Check.Wrong{+others}:
      Equal.cong(List<&2, Value.Json>, Check.Read<List<&2, A>>, x => Check.Wrong{x},
        List.reverse.go(&2, Value.Json, List.reverse.go(&2, Value.Json, errors, Nil{}), others),
        List.append(&2, Value.Json, errors, others), twice_round(Value.Json, errors, Nil{}, others))
    case Check.Wrong{_} Check.Good{_} Check.Good{_}:
      {==}
    case Check.Wrong{_} Check.Good{_} Check.Wrong{_}:
      {==}
    case Check.Wrong{+sofar} Check.Wrong{+errors} Check.Good{_}:
      Equal.cong(List<&2, Value.Json>, Check.Read<List<&2, A>>, x => Check.Wrong{x},
        List.reverse.go(&2, Value.Json, List.reverse.go(&2, Value.Json, errors, sofar), Nil{}),
        List.reverse.go(&2, Value.Json, sofar, errors),
        Equal.trans(List<&2, Value.Json>,
          List.reverse.go(&2, Value.Json, List.reverse.go(&2, Value.Json, errors, sofar), Nil{}),
          List.reverse.go(&2, Value.Json, sofar, List.append(&2, Value.Json, errors, Nil{})),
          List.reverse.go(&2, Value.Json, sofar, errors),
          twice_round(Value.Json, errors, sofar, Nil{}),
          Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>,
            x => List.reverse.go(&2, Value.Json, sofar, x), List.append(&2, Value.Json, errors, Nil{}), errors,
            append_none(Value.Json, errors))))
    case Check.Wrong{+sofar} Check.Wrong{+errors} Check.Wrong{+others}:
      Equal.cong(List<&2, Value.Json>, Check.Read<List<&2, A>>, x => Check.Wrong{x},
        List.reverse.go(&2, Value.Json, List.reverse.go(&2, Value.Json, errors, sofar), others),
        List.reverse.go(&2, Value.Json, sofar, List.append(&2, Value.Json, errors, others)),
        twice_round(Value.Json, errors, sofar, others))

# a loop that read the rest after one value read all of them
law via:
  for -A: Data
  for +done: Check.Read<List<&2, A>>
  for +looped: Check.Read<A>
  for +one: Check.Read<A>
  for +more: Check.Read<List<&2, A>>
  for +out: Check.Read<List<&2, A>>
  for +rest: {out == join(A, Flat.pushed(A, looped, done), more) : Check.Read<List<&2, A>>}
  for +same: {looped == one : Check.Read<A>}
  {out == join(A, done, Check.cons(A, one, more)) : Check.Read<List<&2, A>>}

# by `step`
def via(A, done, looped, one, more, out, rest, same):
  Equal.trans(Check.Read<List<&2, A>>, out, join(A, Flat.pushed(A, one, done), more),
    join(A, done, Check.cons(A, one, more)),
    Equal.trans(Check.Read<List<&2, A>>, out, join(A, Flat.pushed(A, looped, done), more),
      join(A, Flat.pushed(A, one, done), more), rest,
      Equal.cong(Check.Read<A>, Check.Read<List<&2, A>>, x => join(A, Flat.pushed(A, x, done), more),
        looped, one, same)),
    step(A, done, one, more))

# --- the values of a list, the members of a map and of an object ---

# `Flat.numbered` is the function it stands for
law numbered_same:
  for +values: List<&2, Value.Json>
  for +way: List<&2, Value.Json>
  for +n: U32
  for +done: List<&2, Check.At>
  {Flat.numbered(values, way, n, done)
    == List.reverse.go(&2, Check.At, done, Check.numbered(values, way, n)) : List<&2, Check.At>}

# by the values
def numbered_same(values, way, n, done):
  match values:
    case Nil{}:
      {==}
    case Con{+value, +more}:
      numbered_same(more, way, U32.add(n, 1), Check.At{Json.num(N.digits(n)) <> way, value} <> done)

# `Flat.items` is `Check.items`
law items_same:
  for +at: Check.At
  {Flat.items(at) == Check.items(at) : List<&2, Check.At>}

# by `numbered_same`
def items_same(at):
  match at:
    case Check.At{+way, +value}:
      numbered_same(Json.items(value), way, 0, Nil{})

# `Flat.entries` is the function it stands for
law entries_same:
  for +members: List<&2, Dict.Member()>
  for +way: List<&2, Value.Json>
  for +done: List<&2, Check.At>
  {Flat.entries(members, way, done)
    == List.reverse.go(&2, Check.At, done, Check.entries(members, way)) : List<&2, Check.At>}

# by the members
def entries_same(members, way, done):
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{+name, +value}, +more}:
      entries_same(more, way, Check.At{Json.str(name) <> way, value} <> done)

# `Flat.doubled` is the function it stands for
law doubled_same:
  for +members: List<&2, Dict.Member()>
  for +way: List<&2, Value.Json>
  for +done: List<&2, Value.Json>
  {Flat.doubled(members, way, done)
    == List.reverse.go(&2, Value.Json, done, Check.doubled(members, way)) : List<&2, Value.Json>}

# by the members
def doubled_same(members, way, done):
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{+name, +value}, +more}:
      doubled_same(more, way, Check.wrong("duplicate_forbidden", Json.str(name) <> way,
        "Duplicate inputs are not permitted", value, Nil{}) <> done)

# `Flat.keys` is the function it stands for
law keys_same:
  for +members: List<&2, Dict.Member()>
  for +done: List<&2, String>
  {Flat.keys(members, done)
    == List.reverse.go(&2, String, done, S.keys(Value.Json, members)) : List<&2, String>}

# by the members
def keys_same(members, done):
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{+name, _}, +more}:
      keys_same(more, name <> done)

# `Flat.zip` is the function it stands for
law zip_same:
  for -A: Data
  for +names: List<&2, String>
  for +values: List<&2, A>
  for +done: List<&2, S.Named.value(A)>
  {Flat.zip(A, names, values, done)
    == List.reverse.go(&2, S.Named.value(A), done, S.zip(A, names, values)) : List<&2, S.Named.value(A)>}

# by the names and the values
def zip_same(A, names, values, done):
  match names values:
    case Con{+name, +more} Con{+value, +others}:
      zip_same(A, more, others, (name, value) <> done)
    case Con{_, _} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Nil{} Nil{}:
      {==}

# `Flat.named` is `Check.named.values`
law named_same:
  for -A: Data
  for +names: List<&2, String>
  for +got: Check.Read<List<&2, A>>
  {Flat.named(A, names, got) == Check.named.values(A, names, got) : Check.Read<List<&2, S.Named.value(A)>>}

# by `zip_same`
def named_same(A, names, got):
  match got:
    case Check.Wrong{_}:
      {==}
    case Check.Good{+values}:
      Equal.cong(List<&2, S.Named.value(A)>, Check.Read<List<&2, S.Named.value(A)>>, x => Check.Good{x},
        Flat.zip(A, names, values, Nil{}), S.zip(A, names, values), zip_same(A, names, values, Nil{}))

# `Flat.also` is `Check.also`
law also_same:
  for -A: Data
  for +got: Check.Read<A>
  for +errors: List<&2, Value.Json>
  {Flat.also(A, got, errors) == Check.also(A, got, errors) : Check.Read<A>}

# by `append_same`
def also_same(A, got, errors):
  match got errors:
    case Check.Good{_} Nil{}:
      {==}
    case Check.Wrong{_} Nil{}:
      {==}
    case Check.Good{_} Con{_, _}:
      {==}
    case Check.Wrong{+more} Con{+head, +tail}:
      Equal.cong(List<&2, Value.Json>, Check.Read<A>, x => Check.Wrong{x},
        Flat.append(Value.Json, more, head <> tail), List.append(&2, Value.Json, more, head <> tail),
        append_same(Value.Json, more, head <> tail))

# `Flat.both` is `Check.both`
law both_same:
  for -A: Data
  for -B: Data
  for +one: Check.Read<A>
  for +two: Check.Read<B>
  {Flat.both(A, B, one, two) == Check.both(A, B, one, two) : Check.Read<Sigma<&2, &2, A, _ => B>>}

# by `append_same`
def both_same(A, B, one, two):
  match one two:
    case Check.Good{_} Check.Good{_}:
      {==}
    case Check.Wrong{_} Check.Good{_}:
      {==}
    case Check.Good{_} Check.Wrong{_}:
      {==}
    case Check.Wrong{+xs} Check.Wrong{+ys}:
      Equal.cong(List<&2, Value.Json>, Check.Read<Sigma<&2, &2, A, _ => B>>, x => Check.Wrong{x},
        Flat.append(Value.Json, xs, ys), List.append(&2, Value.Json, xs, ys), append_same(Value.Json, xs, ys))

# --- a map ---

# `Flat.map` is `Check.map`
law map_same:
  for -A: Data
  for +at: Check.At
  for +members: List<&2, Dict.Member()>
  for +got: Check.Read<List<&2, A>>
  {Flat.map(A, at, members, got) == Check.map(A, at, members, got) : Check.Read<List<&2, S.Named.value(A)>>}

# by its parts
def map_same(A, at, members, got):
  match at:
    case Check.At{+way, +value}:
      +keys = {S.keys(Value.Json, members) : List<&2, String>}
      +first = {Check.after(List<&2, S.Named.value(A)>, Check.not.map(Check.At{way, value}),
        Check.named.values(A, keys, got)) : Check.Read<List<&2, S.Named.value(A)>>}
      +second = {Check.doubled(Dict.twice(members), way) : List<&2, Value.Json>}
      %Equal.sym(List<&2, String>, Flat.keys(members, Nil{}), keys, keys_same(members, Nil{}))
        : {Flat.also(List<&2, S.Named.value(A)>,
            Check.after(List<&2, S.Named.value(A)>, Check.not.map(Check.At{way, value}), Flat.named(A, _, got)),
            Flat.doubled(Dict.twice(members), way, Nil{}))
          == Check.also(List<&2, S.Named.value(A)>, first, second) : Check.Read<List<&2, S.Named.value(A)>>}
      %Equal.sym(Check.Read<List<&2, S.Named.value(A)>>, Flat.named(A, keys, got), Check.named.values(A, keys, got),
          named_same(A, keys, got))
        : {Flat.also(List<&2, S.Named.value(A)>,
            Check.after(List<&2, S.Named.value(A)>, Check.not.map(Check.At{way, value}), _),
            Flat.doubled(Dict.twice(members), way, Nil{}))
          == Check.also(List<&2, S.Named.value(A)>, first, second) : Check.Read<List<&2, S.Named.value(A)>>}
      %Equal.sym(List<&2, Value.Json>, Flat.doubled(Dict.twice(members), way, Nil{}), second,
          doubled_same(Dict.twice(members), way, Nil{}))
        : {Flat.also(List<&2, S.Named.value(A)>, first, _)
          == Check.also(List<&2, S.Named.value(A)>, first, second) : Check.Read<List<&2, S.Named.value(A)>>}
      also_same(List<&2, S.Named.value(A)>, first, second)

# --- a strict record ---

# `Flat.known.in` is `Check.known.in`, once what is before them is so
law known_in_same:
  for +members: Value.Json
  for +names: List<&2, String>
  for +so: Bool
  {Flat.known.in(members, names, so) == Bool.and(so, Check.known.in(members, names)) : Bool}

# by the members
def known_in_same(members, names, so):
  match members so:
    case Value.JPair{+key, _, +more} True{}:
      known_in_same(more, names, Declared.has(key, names))
    case Value.JBind{+src, +size, _, +more} True{}:
      known_in_same(more, names, Declared.has(Value.span.text(src, size), names))
    case Value.JNull{} False{}:
      {==}
    case Value.JNil{} False{}:
      {==}
    case Value.JBool{_} False{}:
      {==}
    case Value.JNum{_} False{}:
      {==}
    case Value.JStr{_} False{}:
      {==}
    case Value.JArr{_} False{}:
      {==}
    case Value.JObj{_} False{}:
      {==}
    case Value.JCons{_, _} False{}:
      {==}
    case Value.JPair{_, _, _} False{}:
      {==}
    case Value.JSpan{_, _} False{}:
      {==}
    case Value.JBind{_, _, _, _} False{}:
      {==}
    case Value.JNull{} True{}:
      {==}
    case Value.JNil{} True{}:
      {==}
    case Value.JBool{_} True{}:
      {==}
    case Value.JNum{_} True{}:
      {==}
    case Value.JStr{_} True{}:
      {==}
    case Value.JArr{_} True{}:
      {==}
    case Value.JObj{_} True{}:
      {==}
    case Value.JCons{_, _} True{}:
      {==}
    case Value.JSpan{_, _} True{}:
      {==}

# `Flat.known` is the function it stands for
law known_same:
  for +value: Value.Json
  for +names: List<&2, String>
  {Flat.known(value, names) == Check.known(value, names) : Bool}

# by `known_in_same`
def known_same(value, names):
  match value:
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
    case Value.JObj{+members}:
      known_in_same(members, names, True{})
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# `Flat.strays.in` is the function it stands for
law strays_in_same:
  for +members: Value.Json
  for +names: List<&2, String>
  for +way: List<&2, Value.Json>
  for +done: List<&2, Value.Json>
  {Flat.strays.in(members, names, way, done)
    == List.reverse.go(&2, Value.Json, done, Check.strays.in(members, names, way)) : List<&2, Value.Json>}

# a member of no field, before or after what is kept
law stray_kept:
  for +named: Bool
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +more: List<&2, Value.Json>
  for +done: List<&2, Value.Json>
  {List.reverse.go(&2, Value.Json, Check.stray.on(named, way, value, done), more)
    == List.reverse.go(&2, Value.Json, done, Check.stray.on(named, way, value, more)) : List<&2, Value.Json>}

# by whether it has a field
def stray_kept(named, way, value, more, done):
  match named:
    case True{}:
      {==}
    case False{}:
      {==}

# by the members
def strays_in_same(members, names, way, done):
  match members:
    case Value.JPair{+key, +value, +more}:
      +named = {Declared.has(key, names) : Bool}
      +at = {Json.str(key) <> way : List<&2, Value.Json>}
      Equal.trans(List<&2, Value.Json>,
        Flat.strays.in(more, names, way, Check.stray.on(named, at, value, done)),
        List.reverse.go(&2, Value.Json, Check.stray.on(named, at, value, done), Check.strays.in(more, names, way)),
        List.reverse.go(&2, Value.Json, done, Check.stray.on(named, at, value, Check.strays.in(more, names, way))),
        strays_in_same(more, names, way, Check.stray.on(named, at, value, done)),
        stray_kept(named, at, value, Check.strays.in(more, names, way), done))
    case Value.JBind{+src, +size, +value, +more}:
      +key = Value.span.text(src, size)
      +named = {Declared.has(key, names) : Bool}
      +at = {Json.str(key) <> way : List<&2, Value.Json>}
      Equal.trans(List<&2, Value.Json>,
        Flat.strays.in(more, names, way, Check.stray.on(named, at, value, done)),
        List.reverse.go(&2, Value.Json, Check.stray.on(named, at, value, done), Check.strays.in(more, names, way)),
        List.reverse.go(&2, Value.Json, done, Check.stray.on(named, at, value, Check.strays.in(more, names, way))),
        strays_in_same(more, names, way, Check.stray.on(named, at, value, done)),
        stray_kept(named, at, value, Check.strays.in(more, names, way), done))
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
    case Value.JObj{_}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}

# `Flat.strays` is the function it stands for
law strays_same:
  for +value: Value.Json
  for +names: List<&2, String>
  for +way: List<&2, Value.Json>
  {Flat.strays(value, names, way) == Check.strays(value, names, way) : List<&2, Value.Json>}

# by `strays_in_same`
def strays_same(value, names, way):
  match value:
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
    case Value.JObj{+members}:
      strays_in_same(members, names, way, Nil{})
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# `Flat.strict` is the function it stands for
law strict_same:
  for -A: Data
  for +got: Check.Read<A>
  for +names: List<&2, String>
  for +at: Check.At
  {Flat.strict(A, got, names, at) == Check.strict(A, got, names, at) : Check.Read<A>}

# the same, once whether it has another member is known
law strict_on_same:
  for -A: Data
  for +none: Bool
  for +got: Check.Read<A>
  for +value: Value.Json
  for +names: List<&2, String>
  for +way: List<&2, Value.Json>
  {Flat.strict.on(A, none, got, value, names, way) == Check.strict.on(A, none, got, value, names, way)
    : Check.Read<A>}

# by `strays_same` and `also_same`
def strict_on_same(A, none, got, value, names, way):
  match none:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(List<&2, Value.Json>, Flat.strays(value, names, way), Check.strays(value, names, way),
          strays_same(value, names, way))
        : {Flat.also(A, got, _) == Check.also(A, got, Check.strays(value, names, way)) : Check.Read<A>}
      also_same(A, got, Check.strays(value, names, way))

# by `known_same` and `strict_on_same`
def strict_same(A, got, names, at):
  match at:
    case Check.At{+way, +value}:
      %Equal.sym(Bool, Flat.known(value, names), Check.known(value, names), known_same(value, names))
        : {Flat.strict.on(A, _, got, value, names, way)
          == Check.strict.on(A, Check.known(value, names), got, value, names, way) : Check.Read<A>}
      strict_on_same(A, Check.known(value, names), got, value, names, way)

# nothing is read of no values, of any shape
law none_read:
  for +shape: S.Shape
  {Check.read(shape, Nil{}) == Check.Good{Nil{}} : Check.Read<List<&2, S.Of(shape)>>}

# by the shape
def none_read(shape):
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

# and the loop finishes what there was
law none_looped:
  for +shape: S.Shape
  for +done: Check.Read<List<&2, S.Of(shape)>>
  {Flat.loop(shape, Nil{}, done) == Flat.finished(S.Of(shape), done) : Check.Read<List<&2, S.Of(shape)>>}

# by the shape
def none_looped(shape, done):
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

# a record's two parts are read as `read` puts them together
law row_parts:
  for +presence: S.Presence
  for +of: S.Shape
  for +rest: S.Shape
  for +name: String
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +at: Check.At
  for +field: Check.Read<List<&2, S.Of(of)>>
  for +others: Check.Read<List<&2, S.Of(rest)>>
  for +field_is: {field == Check.read(of, Check.given(S.sent(presence, of), way, got))
    : Check.Read<List<&2, S.Of(of)>>}
  for +others_is: {others == Check.read(rest, [at]) : Check.Read<List<&2, S.Of(rest)>>}
  {Flat.both(S.Held(presence, S.Of(of)), S.Of(rest),
      Check.own.once(S.Of(of), presence, way, name, got, at, field), Check.first(S.Of(rest), others))
    == Check.both(S.Held(presence, S.Of(of)), S.Of(rest),
      Check.own.once(S.Of(of), presence, way, name, got, at,
        Check.read(of, Check.given(S.sent(presence, of), way, got))),
      Check.first(S.Of(rest), Check.read(rest, [at])))
    : Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}

# by `both_same`
def row_parts(presence, of, rest, name, way, got, at, field, others, field_is, others_is):
  %field_is
    : {Flat.both(S.Held(presence, S.Of(of)), S.Of(rest),
        Check.own.once(S.Of(of), presence, way, name, got, at, field), Check.first(S.Of(rest), others))
      == Check.both(S.Held(presence, S.Of(of)), S.Of(rest),
        Check.own.once(S.Of(of), presence, way, name, got, at, _),
        Check.first(S.Of(rest), Check.read(rest, [at])))
      : Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
  %others_is
    : {Flat.both(S.Held(presence, S.Of(of)), S.Of(rest),
        Check.own.once(S.Of(of), presence, way, name, got, at, field), Check.first(S.Of(rest), others))
      == Check.both(S.Held(presence, S.Of(of)), S.Of(rest),
        Check.own.once(S.Of(of), presence, way, name, got, at, field),
        Check.first(S.Of(rest), _))
      : Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
  both_same(S.Held(presence, S.Of(of)), S.Of(rest),
    Check.own.once(S.Of(of), presence, way, name, got, at, field), Check.first(S.Of(rest), others))

# --- a value ---

# `Flat.loop` reads what `Check.read` reads after what was read
law loop_same:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +done: Check.Read<List<&2, S.Of(shape)>>
  {Flat.loop(shape, ats, done) == join(S.Of(shape), done, Check.read(shape, ats))
    : Check.Read<List<&2, S.Of(shape)>>}

# `loop_same` of a list read from nothing
def Looped(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +ats: List<&2, Check.At>
) -> Type:
  {Flat.loop(of, ats, Check.Good{Nil{}}) == join(S.Of(of), Check.Good{Nil{}}, Check.read(of, ats))
    : Check.Read<List<&2, S.Of(of)>>}

# a list that a value holds, read from nothing
def inner(
  +of: S.Shape,
  +ats: List<&2, Check.At>,
  same: Looped(of, ats)
) -> {Flat.loop(of, ats, Check.Good{Nil{}}) == Check.read(of, ats) : Check.Read<List<&2, S.Of(of)>>}:
  Equal.trans(Check.Read<List<&2, S.Of(of)>>, Flat.loop(of, ats, Check.Good{Nil{}}),
    join(S.Of(of), Check.Good{Nil{}}, Check.read(of, ats)), Check.read(of, ats), same,
    join_none(S.Of(of), Check.read(of, ats)))

# by the shape, one case for each as `read` has them
def loop_same(shape, ats, done):
  match shape ats:
    case +shape Nil{}:
      %Equal.sym(Check.Read<List<&2, S.Of(shape)>>, Check.read(shape, Nil{}), Check.Good{Nil{}}, none_read(shape))
        : {Flat.loop(shape, Nil{}, done) == join(S.Of(shape), done, _) : Check.Read<List<&2, S.Of(shape)>>}
      %Equal.sym(Check.Read<List<&2, S.Of(shape)>>, Flat.loop(shape, Nil{}, done), Flat.finished(S.Of(shape), done),
          none_looped(shape, done))
        : {_ == join(S.Of(shape), done, Check.Good{Nil{}}) : Check.Read<List<&2, S.Of(shape)>>}
      join_end(S.Of(shape), done)
    case S.Str{} Con{+at, +more}:
      +looped = {Check.text(at) : Check.Read<String>}
      via(String, done, looped,
        Check.text(at),
        Check.read(S.Str{}, more), Flat.loop(S.Str{}, more, Flat.pushed(String, looped, done)),
        loop_same(S.Str{}, more, Flat.pushed(String, looped, done)),
        {==})
    case S.One{+names} Con{+at, +more}:
      +looped = {Check.one(names, at) : Check.Read<String>}
      via(String, done, looped,
        Check.one(names, at),
        Check.read(S.One{names}, more), Flat.loop(S.One{names}, more, Flat.pushed(String, looped, done)),
        loop_same(S.One{names}, more, Flat.pushed(String, looped, done)),
        {==})
    case S.Formed{+form} Con{+at, +more}:
      +looped = {Check.formed(form, at) : Check.Read<String>}
      via(String, done, looped,
        Check.formed(form, at),
        Check.read(S.Formed{form}, more), Flat.loop(S.Formed{form}, more, Flat.pushed(String, looped, done)),
        loop_same(S.Formed{form}, more, Flat.pushed(String, looped, done)),
        {==})
    case S.Whole{+least, +most} Con{+at, +more}:
      +looped = {Check.whole(least, most, at) : Check.Read<U32>}
      via(U32, done, looped,
        Check.whole(least, most, at),
        Check.read(S.Whole{least, most}, more), Flat.loop(S.Whole{least, most}, more, Flat.pushed(U32, looped, done)),
        loop_same(S.Whole{least, most}, more, Flat.pushed(U32, looped, done)),
        {==})
    case S.Signed{+least, +most} Con{+at, +more}:
      +looped = {Check.signed(least, most, at) : Check.Read<N.Int>}
      via(N.Int, done, looped,
        Check.signed(least, most, at),
        Check.read(S.Signed{least, most}, more),
        Flat.loop(S.Signed{least, most}, more, Flat.pushed(N.Int, looped, done)),
        loop_same(S.Signed{least, most}, more, Flat.pushed(N.Int, looped, done)),
        {==})
    case S.Dec{} Con{+at, +more}:
      +looped = {Check.decimal(at) : Check.Read<S.Decimal>}
      via(S.Decimal, done, looped,
        Check.decimal(at),
        Check.read(S.Dec{}, more), Flat.loop(S.Dec{}, more, Flat.pushed(S.Decimal, looped, done)),
        loop_same(S.Dec{}, more, Flat.pushed(S.Decimal, looped, done)),
        {==})
    case S.Flag{} Con{+at, +more}:
      +looped = {Check.flag(at) : Check.Read<Bool>}
      via(Bool, done, looped,
        Check.flag(at),
        Check.read(S.Flag{}, more), Flat.loop(S.Flag{}, more, Flat.pushed(Bool, looped, done)),
        loop_same(S.Flag{}, more, Flat.pushed(Bool, looped, done)),
        {==})
    case S.Obj{} Con{+at, +more}:
      +looped = {Check.object(at) : Check.Read<Value.Json>}
      via(Value.Json, done, looped,
        Check.object(at),
        Check.read(S.Obj{}, more), Flat.loop(S.Obj{}, more, Flat.pushed(Value.Json, looped, done)),
        loop_same(S.Obj{}, more, Flat.pushed(Value.Json, looped, done)),
        {==})
    case S.Any{} Con{+at, +more}:
      +looped = {Check.Good{Check.value.of(at)} : Check.Read<Value.Json>}
      via(Value.Json, done, looped,
        Check.Good{Check.value.of(at)},
        Check.read(S.Any{}, more), Flat.loop(S.Any{}, more, Flat.pushed(Value.Json, looped, done)),
        loop_same(S.Any{}, more, Flat.pushed(Value.Json, looped, done)),
        {==})
    case S.Many{+of} Con{+at, +more}:
      +looped = {Check.after(List<&2, S.Of(of)>, Check.not.list(at), Flat.loop(of, Flat.items(at), Check.Good{Nil{}}))
        : Check.Read<List<&2, S.Of(of)>>}
      via(List<&2, S.Of(of)>, done, looped,
        Check.after(List<&2, S.Of(of)>, Check.not.list(at), Check.read(of, Check.items(at))),
        Check.read(S.Many{of}, more), Flat.loop(S.Many{of}, more, Flat.pushed(List<&2, S.Of(of)>, looped, done)),
        loop_same(S.Many{of}, more, Flat.pushed(List<&2, S.Of(of)>, looped, done)),
        Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<List<&2, S.Of(of)>>,
          x => Check.after(List<&2, S.Of(of)>, Check.not.list(at), x),
          Flat.loop(of, Flat.items(at), Check.Good{Nil{}}), Check.read(of, Check.items(at)),
          %items_same(at)
            : {Flat.loop(of, Flat.items(at), Check.Good{Nil{}}) == Check.read(of, _)
              : Check.Read<List<&2, S.Of(of)>>}
          inner(of, Flat.items(at), loop_same(of, Flat.items(at), Check.Good{Nil{}}))))
    case S.Opt{+of} Con{+at, +more}:
      +looped = {Check.perhaps(S.Of(of), Flat.loop(of, Check.unless.null(at), Check.Good{Nil{}}))
        : Check.Read<Maybe<&2, S.Of(of)>>}
      via(Maybe<&2, S.Of(of)>, done, looped, Check.perhaps(S.Of(of), Check.read(of, Check.unless.null(at))),
        Check.read(S.Opt{of}, more), Flat.loop(S.Opt{of}, more, Flat.pushed(Maybe<&2, S.Of(of)>, looped, done)),
        loop_same(S.Opt{of}, more, Flat.pushed(Maybe<&2, S.Of(of)>, looped, done)),
        Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<Maybe<&2, S.Of(of)>>, x => Check.perhaps(S.Of(of), x),
          Flat.loop(of, Check.unless.null(at), Check.Good{Nil{}}), Check.read(of, Check.unless.null(at)),
          inner(of, Check.unless.null(at), loop_same(of, Check.unless.null(at), Check.Good{Nil{}}))))
    case S.Named{+name, +of} Con{+at, +more}:
      +looped = {Check.first(S.Of(of), Flat.loop(of, [at], Check.Good{Nil{}})) : Check.Read<S.Of(of)>}
      via(S.Of(of), done, looped, Check.first(S.Of(of), Check.read(of, [at])),
        Check.read(S.Named{name, of}, more), Flat.loop(S.Named{name, of}, more, Flat.pushed(S.Of(of), looped, done)),
        loop_same(S.Named{name, of}, more, Flat.pushed(S.Of(of), looped, done)),
        Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<S.Of(of)>, x => Check.first(S.Of(of), x),
          Flat.loop(of, [at], Check.Good{Nil{}}), Check.read(of, [at]),
          inner(of, [at], loop_same(of, [at], Check.Good{Nil{}}))))
    case S.Strict{+of} Con{+at, +more}:
      +got = {Check.first(S.Of(of), Flat.loop(of, [at], Check.Good{Nil{}})) : Check.Read<S.Of(of)>}
      +names = {Declared.names(of) : List<&2, String>}
      +looped = {Flat.strict(S.Of(of), got, names, at) : Check.Read<S.Of(of)>}
      +spec = {Check.first(S.Of(of), Check.read(of, [at])) : Check.Read<S.Of(of)>}
      via(S.Of(of), done, looped, Check.strict(S.Of(of), spec, names, at),
        Check.read(S.Strict{of}, more), Flat.loop(S.Strict{of}, more, Flat.pushed(S.Of(of), looped, done)),
        loop_same(S.Strict{of}, more, Flat.pushed(S.Of(of), looped, done)),
        Equal.trans(Check.Read<S.Of(of)>, looped, Check.strict(S.Of(of), got, names, at),
          Check.strict(S.Of(of), spec, names, at), strict_same(S.Of(of), got, names, at),
          Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<S.Of(of)>,
            x => Check.strict(S.Of(of), Check.first(S.Of(of), x), names, at),
            Flat.loop(of, [at], Check.Good{Nil{}}), Check.read(of, [at]),
            inner(of, [at], loop_same(of, [at], Check.Good{Nil{}})))))
    case S.Dict{+of} Con{+at, +more}:
      +members = {Json.members(Check.value.of(at)) : List<&2, Dict.Member()>}
      +way = {Check.way.of(at) : List<&2, Value.Json>}
      +got = {Flat.loop(of, Flat.entries(members, way, Nil{}), Check.Good{Nil{}}) : Check.Read<List<&2, S.Of(of)>>}
      +looped = {Flat.map(S.Of(of), at, members, got) : Check.Read<List<&2, S.Named.value(S.Of(of))>>}
      +spec = {Check.read(of, Check.entries(members, way)) : Check.Read<List<&2, S.Of(of)>>}
      via(List<&2, S.Named.value(S.Of(of))>, done, looped, Check.map(S.Of(of), at, members, spec),
        Check.read(S.Dict{of}, more),
        Flat.loop(S.Dict{of}, more, Flat.pushed(List<&2, S.Named.value(S.Of(of))>, looped, done)),
        loop_same(S.Dict{of}, more, Flat.pushed(List<&2, S.Named.value(S.Of(of))>, looped, done)),
        Equal.trans(Check.Read<List<&2, S.Named.value(S.Of(of))>>, looped, Check.map(S.Of(of), at, members, got),
          Check.map(S.Of(of), at, members, spec), map_same(S.Of(of), at, members, got),
          Equal.cong(Check.Read<List<&2, S.Of(of)>>, Check.Read<List<&2, S.Named.value(S.Of(of))>>,
            x => Check.map(S.Of(of), at, members, x), got, spec,
            %entries_same(members, way, Nil{})
              : {got == Check.read(of, _) : Check.Read<List<&2, S.Of(of)>>}
            inner(of, Flat.entries(members, way, Nil{}),
              loop_same(of, Flat.entries(members, way, Nil{}), Check.Good{Nil{}})))))
    case S.End{} Con{+at, +more}:
      +looped = {Check.after(Unit, Check.not.record(at), Check.Good{Unit{}}) : Check.Read<Unit>}
      via(Unit, done, looped, looped, Check.read(S.End{}, more),
        Flat.loop(S.End{}, more, Flat.pushed(Unit, looped, done)),
        loop_same(S.End{}, more, Flat.pushed(Unit, looped, done)), {==})
    case S.Row{+name, +says, +presence, +of, +rest} Con{+at, +more}:
      +way = {Json.str(name) <> Check.way.of(at) : List<&2, Value.Json>}
      +got = Check.member(Check.value.of(at), name)
      +given = {Check.given(S.sent(presence, of), way, got) : List<&2, Check.At>}
      +row = {S.Row{name, says, presence, of, rest} : S.Shape}
      +field = {Flat.loop(of, given, Check.Good{Nil{}}) : Check.Read<List<&2, S.Of(of)>>}
      +others = {Flat.loop(rest, [at], Check.Good{Nil{}}) : Check.Read<List<&2, S.Of(rest)>>}
      +held = {Check.own.once(S.Of(of), presence, way, name, got, at, field) : Check.Read<S.Held(presence, S.Of(of))>}
      +tail = {Check.first(S.Of(rest), others) : Check.Read<S.Of(rest)>}
      +looped = {Flat.both(S.Held(presence, S.Of(of)), S.Of(rest), held, tail)
        : Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      +left = {Check.own.once(S.Of(of), presence, way, name, got, at, Check.read(of, given))
        : Check.Read<S.Held(presence, S.Of(of))>}
      +spec = {Check.both(S.Held(presence, S.Of(of)), S.Of(rest), left,
          Check.first(S.Of(rest), Check.read(rest, [at])))
        : Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      via(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, done, looped, spec,
        Check.read(row, more),
        Flat.loop(row, more, Flat.pushed(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, looped, done)),
        loop_same(row, more, Flat.pushed(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, looped, done)),
        row_parts(presence, of, rest, name, way, got, at, field, others,
          inner(of, given, loop_same(of, given, Check.Good{Nil{}})),
          inner(rest, [at], loop_same(rest, [at], Check.Good{Nil{}}))))

# `Flat.read` is `Check.read`
law read_same:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  {Flat.read(shape, ats) == Check.read(shape, ats) : Check.Read<List<&2, S.Of(shape)>>}

# by `loop_same`
def read_same(shape, ats):
  inner(shape, ats, loop_same(shape, ats, Check.Good{Nil{}}))

# `Flat.field` is `Check.field`
law field_same:
  for +presence: S.Presence
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +input: Value.Json
  {Flat.field(presence, shape, way, got, input) == Check.field(presence, shape, way, got, input)
    : Check.Read<S.Held(presence, S.Of(shape))>}

# by `read_same`
def field_same(presence, shape, way, got, input):
  +given = {Check.given(S.sent(presence, shape), way, got) : List<&2, Check.At>}
  Equal.cong(Check.Read<List<&2, S.Of(shape)>>, Check.Read<S.Held(presence, S.Of(shape))>,
    x => Check.after(S.Held(presence, S.Of(shape)), Check.lacking(presence, way, got, input),
      Check.held(presence, S.Of(shape), x)),
    Flat.read(shape, given), Check.read(shape, given), read_same(shape, given))
