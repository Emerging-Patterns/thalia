# The readers again, as loops: what `read` of check.bend reads and tells, where
# a list, a map or an object may hold as many as a client likes to send. A
# JavaScript build takes a step of its stack for each call that is not the last
# thing a function does, and has some tens of thousands.
#
# What is read so far is a `Read` of a list whose values and errors are the last
# first; `pushed` adds what was read of one value, and `finished` turns both.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./shape.bend as S
import ./check.bend as Check
import ./number.bend as N
import ./declared.bend as Declared
import ./dict.bend as Dict

# `List.append`, by turning the first list round twice
def append(-A: Data, one: List<&2, A>, two: List<&2, A>) -> List<&2, A>:
  List.reverse.go(&2, A, List.reverse(&2, A, one), two)

# --- reading two things ---

# as `Check.both`
def both(
  -A: Data,
  -B: Data,
  one: Check.Read<A>,
  two: Check.Read<B>
) -> Check.Read<Sigma<&2, &2, A, _ => B>>:
  match one two:
    case Check.Good{x} Check.Good{y}:
      Check.Good{(x, y)}
    case Check.Wrong{xs} Check.Good{_}:
      Check.Wrong{xs}
    case Check.Good{_} Check.Wrong{ys}:
      Check.Wrong{ys}
    case Check.Wrong{xs} Check.Wrong{ys}:
      Check.Wrong{append(Value.Json, xs, ys)}

# as `Check.also`
def also(-A: Data, got: Check.Read<A>, errors: List<&2, Value.Json>) -> Check.Read<A>:
  match got errors:
    case got Nil{}:
      got
    case Check.Good{_} errors:
      Check.Wrong{errors}
    case Check.Wrong{more} errors:
      Check.Wrong{append(Value.Json, more, errors)}

# one value read, added to those read so far
def pushed(
  -A: Data,
  one: Check.Read<A>,
  done: Check.Read<List<&2, A>>
) -> Check.Read<List<&2, A>>:
  match one done:
    case Check.Good{x} Check.Good{xs}:
      Check.Good{x <> xs}
    case Check.Wrong{errors} Check.Good{_}:
      Check.Wrong{List.reverse.go(&2, Value.Json, errors, Nil{})}
    case Check.Good{_} Check.Wrong{sofar}:
      Check.Wrong{sofar}
    case Check.Wrong{errors} Check.Wrong{sofar}:
      Check.Wrong{List.reverse.go(&2, Value.Json, errors, sofar)}

# all that was read, in the order of the values
def finished(-A: Data, done: Check.Read<List<&2, A>>) -> Check.Read<List<&2, A>>:
  match done:
    case Check.Good{values}:
      Check.Good{List.reverse(&2, A, values)}
    case Check.Wrong{errors}:
      Check.Wrong{List.reverse(&2, Value.Json, errors)}

# --- a strict record ---

# as `Check.known.in`, stopping at the first that is another
def known.in(members: Value.Json, +names: List<&2, String>, so: Bool) -> Bool:
  match members so:
    case _ False{}:
      False{}
    case Value.JPair{key, _, more} True{}:
      known.in(more, names, Declared.has(key, names))
    case Value.JBind{src, size, _, more} True{}:
      known.in(more, names, Declared.has(Value.span.text(src, size), names))
    case _ True{}:
      True{}

# as `Check.known`
def known(value: Value.Json, names: List<&2, String>) -> Bool:
  match value:
    case Value.JObj{members}:
      known.in(members, names, True{})
    case _:
      True{}

# as `Check.strays.in`, after those done, the last first
def strays.in(
  members: Value.Json,
  +names: List<&2, String>,
  +way: List<&2, Value.Json>,
  done: List<&2, Value.Json>
) -> List<&2, Value.Json>:
  match members:
    case Value.JPair{+key, value, more}:
      strays.in(more, names, way, Check.stray.on(Declared.has(key, names), Json.str(key) <> way, value, done))
    case Value.JBind{src, size, value, more}:
      +key = Value.span.text(src, size)
      strays.in(more, names, way, Check.stray.on(Declared.has(key, names), Json.str(key) <> way, value, done))
    case _:
      List.reverse(&2, Value.Json, done)

# as `Check.strays`
def strays(value: Value.Json, names: List<&2, String>, way: List<&2, Value.Json>) -> List<&2, Value.Json>:
  match value:
    case Value.JObj{members}:
      strays.in(members, names, way, Nil{})
    case _:
      Nil{}

# as `Check.strict.on`
def strict.on(
  -A: Data,
  none: Bool,
  got: Check.Read<A>,
  value: Value.Json,
  names: List<&2, String>,
  way: List<&2, Value.Json>
) -> Check.Read<A>:
  match none:
    case True{}:
      got
    case False{}:
      also(A, got, strays(value, names, way))

# as `Check.strict`
def strict(-A: Data, got: Check.Read<A>, names: List<&2, String>, at: Check.At) -> Check.Read<A>:
  Check.At{way, +value} = at
  +names = names
  strict.on(A, known(value, names), got, value, names, way)

# --- lists, maps and objects ---

# as `Check.numbered`, the last first after those done
def numbered(
  values: List<&2, Value.Json>,
  +way: List<&2, Value.Json>,
  +n: U32,
  done: List<&2, Check.At>
) -> List<&2, Check.At>:
  match values:
    case Nil{}:
      List.reverse(&2, Check.At, done)
    case Con{value, more}:
      numbered(more, way, U32.add(n, 1), Check.At{Json.num(N.digits(n)) <> way, value} <> done)

# as `Check.items`
def items(at: Check.At) -> List<&2, Check.At>:
  Check.At{way, value} = at
  numbered(Json.items(value), way, 0, Nil{})

# as `Check.entries`, after those done
def entries(
  members: List<&2, Dict.Member()>,
  +way: List<&2, Value.Json>,
  done: List<&2, Check.At>
) -> List<&2, Check.At>:
  match members:
    case Nil{}:
      List.reverse(&2, Check.At, done)
    case Con{Tuple{name, value}, more}:
      entries(more, way, Check.At{Json.str(name) <> way, value} <> done)

# as `Check.doubled`, after those done
def doubled(
  members: List<&2, Dict.Member()>,
  +way: List<&2, Value.Json>,
  done: List<&2, Value.Json>
) -> List<&2, Value.Json>:
  match members:
    case Nil{}:
      List.reverse(&2, Value.Json, done)
    case Con{Tuple{name, value}, more}:
      doubled(more, way, Check.wrong("duplicate_forbidden", Json.str(name) <> way,
        "Duplicate inputs are not permitted", value, Nil{}) <> done)

# as `S.keys`, after those done
def keys(members: List<&2, Dict.Member()>, done: List<&2, String>) -> List<&2, String>:
  match members:
    case Nil{}:
      List.reverse(&2, String, done)
    case Con{Tuple{name, _}, more}:
      keys(more, name <> done)

# as `S.zip`, after those done
def zip(
  -A: Data,
  names: List<&2, String>,
  values: List<&2, A>,
  done: List<&2, S.Named.value(A)>
) -> List<&2, S.Named.value(A)>:
  match names values:
    case Con{name, more} Con{value, others}:
      zip(A, more, others, (name, value) <> done)
    case _ _:
      List.reverse(&2, S.Named.value(A), done)

# as `Check.named.values`
def named(
  -A: Data,
  names: List<&2, String>,
  got: Check.Read<List<&2, A>>
) -> Check.Read<List<&2, S.Named.value(A)>>:
  match got:
    case Check.Wrong{errors}:
      Check.Wrong{errors}
    case Check.Good{values}:
      Check.Good{zip(A, names, values, Nil{})}

# as `S.items`, after those done
def values(-A: Data, members: List<&2, S.Named.value(A)>, done: List<&2, A>) -> List<&2, A>:
  match members:
    case Nil{}:
      List.reverse(&2, A, done)
    case Con{Tuple{_, value}, more}:
      values(A, more, value <> done)

# as `Check.map`
def map(
  -A: Data,
  +at: Check.At,
  +members: List<&2, Dict.Member()>,
  got: Check.Read<List<&2, A>>
) -> Check.Read<List<&2, S.Named.value(A)>>:
  Check.At{way, _value} = at
  also(List<&2, S.Named.value(A)>,
    Check.after(List<&2, S.Named.value(A)>, Check.not.map(at), named(A, keys(members, Nil{}), got)),
    doubled(Dict.twice(members), way, Nil{}))

# --- a value ---

# as `Check.read`: each value read by itself and added to those before
def loop(  # noqa: S010 one case a shape
  +shape: S.Shape,
  ats: List<&2, Check.At>,
  done: Check.Read<List<&2, S.Of(shape)>>
) -> Check.Read<List<&2, S.Of(shape)>>:
  match shape ats:
    case _ Nil{}:
      finished(S.Of(shape), done)
    case S.Str{} Con{at, more}:
      loop(S.Str{}, more, pushed(String, Check.text(at), done))
    case S.One{+names} Con{at, more}:
      loop(S.One{names}, more, pushed(String, Check.one(names, at), done))
    case S.Formed{+form} Con{at, more}:
      loop(S.Formed{form}, more, pushed(String, Check.formed(form, at), done))
    case S.Whole{+least, +most} Con{at, more}:
      loop(S.Whole{least, most}, more, pushed(U32, Check.whole(least, most, at), done))
    case S.Signed{+least, +most} Con{at, more}:
      loop(S.Signed{least, most}, more, pushed(N.Int, Check.signed(least, most, at), done))
    case S.Dec{} Con{at, more}:
      loop(S.Dec{}, more, pushed(S.Decimal, Check.decimal(at), done))
    case S.Flag{} Con{at, more}:
      loop(S.Flag{}, more, pushed(Bool, Check.flag(at), done))
    case S.Obj{} Con{at, more}:
      loop(S.Obj{}, more, pushed(Value.Json, Check.object(at), done))
    case S.Any{} Con{at, more}:
      loop(S.Any{}, more, pushed(Value.Json, Check.Good{Check.value.of(at)}, done))
    case S.Many{+of} Con{+at, more}:
      loop(S.Many{of}, more, pushed(List<&2, S.Of(of)>,
        Check.after(List<&2, S.Of(of)>, Check.not.list(at), loop(of, items(at), Check.Good{Nil{}})), done))
    case S.Opt{+of} Con{at, more}:
      loop(S.Opt{of}, more, pushed(Maybe<&2, S.Of(of)>,
        Check.perhaps(S.Of(of), loop(of, Check.unless.null(at), Check.Good{Nil{}})), done))
    case S.Named{+name, +of} Con{at, more}:
      loop(S.Named{name, of}, more, pushed(S.Of(of), Check.first(S.Of(of), loop(of, [at], Check.Good{Nil{}})), done))
    case S.Strict{+of} Con{+at, more}:
      loop(S.Strict{of}, more, pushed(S.Of(of),
        strict(S.Of(of), Check.first(S.Of(of), loop(of, [at], Check.Good{Nil{}})), Declared.names(of), at), done))
    case S.Dict{+of} Con{+at, more}:
      +members = {Json.members(Check.value.of(at)) : List<&2, Dict.Member()>}
      loop(S.Dict{of}, more, pushed(List<&2, S.Named.value(S.Of(of))>,
        map(S.Of(of), at, members, loop(of, entries(members, Check.way.of(at), Nil{}), Check.Good{Nil{}})), done))
    case S.End{} Con{at, more}:
      loop(S.End{}, more, pushed(Unit, Check.after(Unit, Check.not.record(at), Check.Good{Unit{}}), done))
    case S.Row{+name, +says, +presence, +of, +rest} Con{+at, more}:
      +way = {Json.str(name) <> Check.way.of(at) : List<&2, Value.Json>}
      +got = Check.member(Check.value.of(at), name)
      loop(S.Row{name, says, presence, of, rest}, more, pushed(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        both(S.Held(presence, S.Of(of)), S.Of(rest),
          Check.own.once(S.Of(of), presence, way, name, got, at,
            loop(of, Check.given(S.sent(presence, of), way, got), Check.Good{Nil{}})),
          Check.first(S.Of(rest), loop(rest, [at], Check.Good{Nil{}}))),
        done))

# as `Check.read`
def read(+shape: S.Shape, ats: List<&2, Check.At>) -> Check.Read<List<&2, S.Of(shape)>>:
  loop(shape, ats, Check.Good{Nil{}})

# as `Check.field`
def field(
  +presence: S.Presence,
  +shape: S.Shape,
  +way: List<&2, Value.Json>,
  +got: Maybe<&2, Value.Json>,
  input: Value.Json
) -> Check.Read<S.Held(presence, S.Of(shape))>:
  Check.after(S.Held(presence, S.Of(shape)), Check.lacking(presence, way, got, input),
    Check.held(presence, S.Of(shape), read(shape, Check.given(S.sent(presence, shape), way, got))))

# --- writing ---

# names, each with its value, the last first: `S.paired`, on the way there
def pairs(
  names: List<&2, String>,
  values: List<&2, Value.Json>,
  done: List<&2, Sigma<&2, &2, String, _ => Value.Json>>
) -> List<&2, Sigma<&2, &2, String, _ => Value.Json>>:
  match names values:
    case Con{name, more} Con{value, others}:
      pairs(more, others, (name, value) <> done)
    case _ _:
      done

# the members those make before these
def members(done: List<&2, Sigma<&2, &2, String, _ => Value.Json>>, after: Value.Json) -> Value.Json:
  match done:
    case Nil{}:
      after
    case Con{Tuple{name, value}, more}:
      members(more, Value.JPair{name, value, after})

# as `S.paired`
def paired(names: List<&2, String>, values: List<&2, Value.Json>) -> Value.Json:
  members(pairs(names, values, Nil{}), Value.JNil{})

# as `S.keys`, of a map's value, after those done
def names(-A: Data, members: List<&2, S.Named.value(A)>, done: List<&2, String>) -> List<&2, String>:
  match members:
    case Nil{}:
      List.reverse(&2, String, done)
    case Con{Tuple{name, _}, more}:
      names(A, more, name <> done)

# The writer takes a value in as many lists as `lists` says: none for the one
# value of a shape, one for the values of a list. So one function writes both,
# and no value is put in a list of its own to be written.

# a value of `A` in so many lists
def Listed(lists: Nat, A: Data) -> Data:
  match lists:
    case 0n:
      A
    case 1n+inner:
      List<&2, Listed(inner, A)>

# what is written of it: the JSON value in as many lists
def Written(lists: Nat) -> Data:
  match lists:
    case 0n:
      Value.Json
    case 1n+inner:
      List<&2, Written(inner)>

# what a list has written so far, the last first; one value keeps nothing
def Sofar(lists: Nat) -> Data:
  match lists:
    case 0n:
      Unit
    case 1n+inner:
      List<&2, Written(inner)>

# nothing written yet
def unwritten(lists: Nat) -> Sofar(lists):
  match lists:
    case 0n:
      Unit{}
    case 1n+_:
      Nil{}

# `S.put` of one value: an object with one more member, before the others
def member(name: String, value: Value.Json, obj: Value.Json) -> Value.Json:
  match obj:
    case Value.JObj{members}:
      Value.JObj{Value.JPair{name, value, members}}
    case obj:
      obj

# as `S.write`, of one value or a list of them; a list is written by a loop
def put(
  +shape: S.Shape,
  +lists: Nat,
  value: Listed(lists, S.Of(shape)),
  done: Sofar(lists)
) -> Written(lists):
  match shape lists value:
    case shape 1n+inner Nil{}:
      List.reverse(&2, Written(inner), done)
    # a list of values with no parts takes no call for each
    case S.Str{} 1n+0n Con{value, more}:
      put(S.Str{}, 1n, more, Json.str(value) <> done)
    case S.One{+names} 1n+0n Con{value, more}:
      put(S.One{names}, 1n, more, Json.str(value) <> done)
    case S.Formed{+form} 1n+0n Con{value, more}:
      put(S.Formed{form}, 1n, more, Json.str(value) <> done)
    case S.Whole{+low, +high} 1n+0n Con{value, more}:
      put(S.Whole{low, high}, 1n, more, Json.num(N.digits(value)) <> done)
    case S.Signed{+low, +high} 1n+0n Con{value, more}:
      put(S.Signed{low, high}, 1n, more, Json.num(N.show(value)) <> done)
    case S.Dec{} 1n+0n Con{S.Decimal{digits}, more}:
      put(S.Dec{}, 1n, more, Json.num(digits) <> done)
    case S.Flag{} 1n+0n Con{value, more}:
      put(S.Flag{}, 1n, more, Json.bool(value) <> done)
    case S.Obj{} 1n+0n Con{value, more}:
      put(S.Obj{}, 1n, more, value <> done)
    case S.Any{} 1n+0n Con{value, more}:
      put(S.Any{}, 1n, more, value <> done)
    case +shape 1n+(+inner) Con{value, more}:
      put(shape, 1n+inner, more, put(shape, inner, value, unwritten(inner)) <> done)
    case S.Str{} 0n value:
      Json.str(value)
    case S.One{_} 0n value:
      Json.str(value)
    case S.Formed{_} 0n value:
      Json.str(value)
    case S.Whole{_, _} 0n value:
      Json.num(N.digits(value))
    case S.Signed{_, _} 0n value:
      Json.num(N.show(value))
    case S.Dec{} 0n S.Decimal{digits}:
      Json.num(digits)
    case S.Flag{} 0n value:
      Json.bool(value)
    case S.Obj{} 0n value:
      value
    case S.Any{} 0n value:
      value
    case S.Many{of} 0n value:
      Json.arr(put(of, 1n, value, Nil{}))
    case S.Opt{_} 0n None{}:
      Json.null()
    case S.Opt{of} 0n Some{value}:
      put(of, 0n, value, Unit{})
    case S.Named{_, of} 0n value:
      put(of, 0n, value, Unit{})
    case S.Strict{of} 0n value:
      put(of, 0n, value, Unit{})
    case S.Dict{+of} 0n +value:
      Value.JObj{paired(names(S.Of(of), value, Nil{}),
        put(of, 1n, values(S.Of(of), value, Nil{}), Nil{}))}
    case S.End{} 0n _:
      Json.obj(Nil{})
    case S.Row{name, _, S.Needed{}, of, rest} 0n Tuple{value, others}:
      member(name, put(of, 0n, value, Unit{}), put(rest, 0n, others, Unit{}))
    case S.Row{name, _, S.Or{_}, of, rest} 0n Tuple{value, others}:
      member(name, put(of, 0n, value, Unit{}), put(rest, 0n, others, Unit{}))
    case S.Row{_, _, S.Optional{}, _, rest} 0n Tuple{None{}, others}:
      put(rest, 0n, others, Unit{})
    case S.Row{name, _, S.Optional{}, of, rest} 0n Tuple{Some{value}, others}:
      member(name, put(of, 0n, value, Unit{}), put(rest, 0n, others, Unit{}))
    case S.Row{_, _, S.Omittable{}, _, rest} 0n Tuple{None{}, others}:
      put(rest, 0n, others, Unit{})
    case S.Row{name, _, S.Omittable{}, of, rest} 0n Tuple{Some{value}, others}:
      member(name, put(of, 0n, value, Unit{}), put(rest, 0n, others, Unit{}))

# as `S.json`
def json(+shape: S.Shape, value: S.Of(shape)) -> Value.Json:
  put(shape, 0n, value, Unit{})
