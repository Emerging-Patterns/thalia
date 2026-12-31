# What check.bend makes of a map: what it tells, and what is so of what it
# reads.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../check.bend as Check
import ../declared.bend as Declared
import ../dict.bend as Dict
import ../shape.bend as S
import ./defs/reads.bend as Defs
import ./bools.bend as Bools
import ./strict.bend as Strict
import ./dict.bend as Facts

# nothing is read of no values, whatever the shape
def read.none(shape: S.Shape) -> {Check.read(shape, []) == Check.Good{[]} : Check.Read<List<&2, S.Of(shape)>>}:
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
    case S.Many{_}:
      {==}
    case S.Opt{_}:
      {==}
    case S.Named{_, _}:
      {==}
    case S.Obj{}:
      {==}
    case S.Any{}:
      {==}
    case S.End{}:
      {==}
    case S.Row{_, _, _, _, _}:
      {==}
    case S.Strict{_}:
      {==}
    case S.Dict{_}:
      {==}

# nothing after some errors is those errors
def app.none(xs: List<&2, Value.Json>) -> {xs == List.append(&2, Value.Json, xs, []) : List<&2, Value.Json>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, yy => x <> yy, more,
        List.append(&2, Value.Json, more, []), app.none(more))

# what is told of a value read with some errors beside it
def also.errors(
  -A: Data,
  got: Check.Read<A>,
  errors: List<&2, Value.Json>
) -> {Check.errors.of(A, Check.also(A, got, errors))
  == List.append(&2, Value.Json, Check.errors.of(A, got), errors) : List<&2, Value.Json>}:
  match got errors:
    case Check.Good{_} Nil{}:
      {==}
    case Check.Good{_} Con{_, _}:
      {==}
    case Check.Wrong{+bad} Nil{}:
      app.none(bad)
    case Check.Wrong{_} Con{_, _}:
      {==}

# naming the values changes nothing that is told
def named.errors(
  -A: Data,
  +names: List<&2, String>,
  got: Check.Read<List<&2, A>>
) -> {Check.errors.of(List<&2, S.Named.value(A)>, Check.named.values(A, names, got))
  == Check.errors.of(List<&2, A>, got) : List<&2, Value.Json>}:
  match got:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

# a list of one read is told what that one is
def cons.errors(
  -A: Data,
  got: Check.Read<A>
) -> {Check.errors.of(List<&2, A>, Check.cons(A, got, Check.Good{[]})) == Check.errors.of(A, got)
  : List<&2, Value.Json>}:
  match got:
    case Check.Good{_}:
      {==}
    case Check.Wrong{+bad}:
      {==}

# with no error to start with, what was read stays
def after.none(
  -A: Data,
  got: Check.Read<A>
) -> {Check.after(A, [], got) == got : Check.Read<A>}:
  match got:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

# a map that is an object is told what its values are, then its repeats
def tells(
  +of: S.Shape,
  +way: List<&2, Value.Json>,
  +value: Value.Json,
  +object: {Json.is_obj(value) == True{} : Bool}
) -> {Check.errors.of(List<&2, S.Of(S.Dict{of})>, Check.read(S.Dict{of}, [Check.At{way, value}]))
  == List.append(&2, Value.Json,
    Check.errors.of(List<&2, S.Of(of)>, Check.read(of, Check.entries(Json.members(value), way))),
    Check.doubled(Dict.twice(Json.members(value)), way))
  : List<&2, Value.Json>}:
  +members = {Json.members(value) : List<&2, Dict.Member()>}
  +got = {Check.read(of, Check.entries(members, way)) : Check.Read<List<&2, S.Of(of)>>}
  +named = {Check.named.values(S.Of(of), S.keys(Value.Json, members), got)
    : Check.Read<List<&2, S.Named.value(S.Of(of))>>}
  +repeats = {Check.doubled(Dict.twice(members), way) : List<&2, Value.Json>}
  +at = {Check.At{way, value} : Check.At}
  %Equal.sym(List<&2, Value.Json>,
      Check.errors.of(List<&2, S.Of(S.Dict{of})>, Check.cons(S.Of(S.Dict{of}),
        Check.map(S.Of(of), at, members, got), Check.Good{[]})),
      Check.errors.of(S.Of(S.Dict{of}), Check.map(S.Of(of), at, members, got)),
      cons.errors(S.Of(S.Dict{of}), Check.map(S.Of(of), at, members, got))) :
    {_ == List.append(&2, Value.Json, Check.errors.of(List<&2, S.Of(of)>, got), repeats) : List<&2, Value.Json>}
  %Equal.sym(Bool, Json.is_obj(value), True{}, object) :
    {Check.errors.of(S.Of(S.Dict{of}), Check.also(S.Of(S.Dict{of}), Check.after(S.Of(S.Dict{of}),
        Check.none.if(_, _u => Check.errors.of(Unit, Check.refuse(Unit, "dict_type", "a valid dictionary", at))),
        named), repeats))
      == List.append(&2, Value.Json, Check.errors.of(List<&2, S.Of(of)>, got), repeats) : List<&2, Value.Json>}
  %Equal.sym(Check.Read<S.Of(S.Dict{of})>, Check.after(S.Of(S.Dict{of}), [], named), named,
      after.none(S.Of(S.Dict{of}), named)) :
    {Check.errors.of(S.Of(S.Dict{of}), Check.also(S.Of(S.Dict{of}), _, repeats))
      == List.append(&2, Value.Json, Check.errors.of(List<&2, S.Of(of)>, got), repeats) : List<&2, Value.Json>}
  %Equal.sym(List<&2, Value.Json>, Check.errors.of(S.Of(S.Dict{of}), Check.also(S.Of(S.Dict{of}), named, repeats)),
      List.append(&2, Value.Json, Check.errors.of(S.Of(S.Dict{of}), named), repeats),
      also.errors(S.Of(S.Dict{of}), named, repeats)) :
    {_ == List.append(&2, Value.Json, Check.errors.of(List<&2, S.Of(of)>, got), repeats) : List<&2, Value.Json>}
  Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, xx => List.append(&2, Value.Json, xx, repeats),
    Check.errors.of(S.Of(S.Dict{of}), named), Check.errors.of(List<&2, S.Of(of)>, got),
    named.errors(S.Of(of), S.keys(Value.Json, members), got))

# the same, once the value is known to have no member
def empty(
  +of: S.Shape,
  +way: List<&2, Value.Json>,
  +value: Value.Json,
  +other: {Json.is_obj(value) == False{} : Bool},
  +none: {Json.members(value) == [] : List<&2, Dict.Member()>}
) -> {Check.read(S.Dict{of}, [Check.At{way, value}])
  == Check.Wrong{[Check.wrong("dict_type", way, "Input should be a valid dictionary", value, Nil{})]}
  : Check.Read<List<&2, S.Of(S.Dict{of})>>}:
  +at = {Check.At{way, value} : Check.At}
  %Equal.sym(List<&2, Dict.Member()>, Json.members(value), [], none) :
    {Check.cons(S.Of(S.Dict{of}), Check.map(S.Of(of), at, _, Check.read(of, Check.entries(_, way))), Check.Good{[]})
      == Check.Wrong{[Check.wrong("dict_type", way, "Input should be a valid dictionary", value, Nil{})]}
      : Check.Read<List<&2, S.Of(S.Dict{of})>>}
  %Equal.sym(Check.Read<List<&2, S.Of(of)>>, Check.read(of, []), Check.Good{[]}, read.none(of)) :
    {Check.cons(S.Of(S.Dict{of}), Check.map(S.Of(of), at, [], _), Check.Good{[]})
      == Check.Wrong{[Check.wrong("dict_type", way, "Input should be a valid dictionary", value, Nil{})]}
      : Check.Read<List<&2, S.Of(S.Dict{of})>>}
  %Equal.sym(Bool, Json.is_obj(value), False{}, other) :
    {Check.cons(S.Of(S.Dict{of}), Check.also(S.Of(S.Dict{of}), Check.after(S.Of(S.Dict{of}),
        Check.none.if(_, _u => Check.errors.of(Unit, Check.refuse(Unit, "dict_type", "a valid dictionary", at))),
        Check.Good{[]}), []), Check.Good{[]})
      == Check.Wrong{[Check.wrong("dict_type", way, "Input should be a valid dictionary", value, Nil{})]}
      : Check.Read<List<&2, S.Of(S.Dict{of})>>}
  {==}

# what is no object has no member, and is told that
def not_object(
  +of: S.Shape,
  +way: List<&2, Value.Json>,
  value: Value.Json,
  +other: {Json.is_obj(value) == False{} : Bool}
) -> {Check.read(S.Dict{of}, [Check.At{way, value}])
  == Check.Wrong{[Check.wrong("dict_type", way, "Input should be a valid dictionary", value, Nil{})]}
  : Check.Read<List<&2, S.Of(S.Dict{of})>>}:
  match value:
    case Value.JObj{_}:
      Empty.absurd({Check.read(S.Dict{of}, [Check.At{way, value}])
        == Check.Wrong{[Check.wrong("dict_type", way, "Input should be a valid dictionary", value, Nil{})]}
        : Check.Read<List<&2, S.Of(S.Dict{of})>>}, Bools.impossible(Equal.sym(Bool, True{}, False{}, other)))
    case Value.JNull{}:
      empty(of, way, Value.JNull{}, {==}, {==})
    case Value.JBool{+bb}:
      empty(of, way, Value.JBool{bb}, {==}, {==})
    case Value.JNum{+raw}:
      empty(of, way, Value.JNum{raw}, {==}, {==})
    case Value.JStr{+txt}:
      empty(of, way, Value.JStr{txt}, {==}, {==})
    case Value.JArr{+cells}:
      empty(of, way, Value.JArr{cells}, {==}, {==})
    case Value.JNil{}:
      empty(of, way, Value.JNil{}, {==}, {==})
    case Value.JCons{+x, +more}:
      empty(of, way, Value.JCons{x, more}, {==}, {==})
    case Value.JPair{+key, +val, +more}:
      empty(of, way, Value.JPair{key, val, more}, {==}, {==})
    case Value.JSpan{+src, +size}:
      empty(of, way, Value.JSpan{src, size}, {==}, {==})
    case Value.JBind{+src, +size, +val, +more}:
      empty(of, way, Value.JBind{src, size, val, more}, {==}, {==})

# whether something was read
def was(-A: Data, got: Check.Read<A>) -> Bool:  # noqa: L001 only proofs read it
  match got:
    case Check.Good{_}:
      True{}
    case Check.Wrong{_}:
      False{}

# one read in a list of one was read alone
def cons.good(
  -A: Data,
  got: Check.Read<A>,
  +x: A,
  eq: {Check.cons(A, got, Check.Good{[]}) == Check.Good{[x]} : Check.Read<List<&2, A>>}
) -> {got == Check.Good{x} : Check.Read<A>}:
  match got:
    case Check.Good{+y}:
      Equal.cong(Check.Read<List<&2, A>>, Check.Read<A>, list => Check.first(A, list),
        Check.Good{[y]}, Check.Good{[x]}, eq)
    case Check.Wrong{+bad}:
      Empty.absurd({Check.Wrong{bad} == Check.Good{x} : Check.Read<A>}, Bools.impossible(
        Equal.cong(Check.Read<List<&2, A>>, Bool, list => was(List<&2, A>, list),
          Check.Wrong{bad}, Check.Good{[x]}, eq)))

# nothing is read after errors
def after.good(
  -A: Data,
  errors: List<&2, Value.Json>,
  +got: Check.Read<A>,
  +x: A,
  eq: {Check.after(A, errors, got) == Check.Good{x} : Check.Read<A>}
) -> {got == Check.Good{x} : Check.Read<A>}:
  match errors got:
    case Nil{} Check.Good{_}:
      eq
    case Nil{} Check.Wrong{_}:
      eq
    case Con{+one, +more} Check.Good{+y}:
      Empty.absurd({Check.Good{y} == Check.Good{x} : Check.Read<A>}, Bools.impossible(
        Equal.cong(Check.Read<A>, Bool, got => was(A, got), Check.Wrong{one <> more}, Check.Good{x}, eq)))
    case Con{+one, +more} Check.Wrong{+bad}:
      Empty.absurd({Check.Wrong{bad} == Check.Good{x} : Check.Read<A>}, Bools.impossible(
        Equal.cong(Check.Read<A>, Bool, got => was(A, got),
          Check.Wrong{List.append(&2, Value.Json, one <> more, bad)}, Check.Good{x}, eq)))

# with nothing to tell, no member was told of
def told.none(
  members: List<&2, Dict.Member()>,
  +way: List<&2, Value.Json>,
  eq: {Check.doubled(members, way) == [] : List<&2, Value.Json>}
) -> {members == [] : List<&2, Dict.Member()>}:
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{+name, +value}, +more}:
      Empty.absurd({(name, value) <> more == [] : List<&2, Dict.Member()>}, Bools.impossible(
        Equal.cong(List<&2, Value.Json>, Bool, errors => Strict.bare(errors),
          Check.doubled((name, value) <> more, way), [], eq)))

# a name not among the keys is not among those that have a value
def zip.has(
  -A: Data,
  keys: List<&2, String>,
  values: List<&2, A>,
  +name: String,
  +absent: {Declared.has(name, keys) == False{} : Bool}
) -> {Declared.has(name, S.keys(A, S.zip(A, keys, values))) == False{} : Bool}:
  match keys values:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+key, +more} Con{+value, +others}:
      +one = {String.eq(name, key) : Bool}
      +later = {Declared.has(name, more) : Bool}
      %Equal.sym(Bool, one, False{}, Bools.neither_left(one, later, absent)) :
        {Bool.or(_, Declared.has(name, S.keys(A, S.zip(A, more, others)))) == False{} : Bool}
      zip.has(A, more, others, name, Bools.neither_right(one, later, absent))

# names that come once still do when each has its value
def zip.once(
  -A: Data,
  keys: List<&2, String>,
  values: List<&2, A>,
  +once: {Declared.distinct(keys) == True{} : Bool}
) -> {Declared.distinct(S.keys(A, S.zip(A, keys, values))) == True{} : Bool}:
  match keys values:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+name, +more} Con{+value, +others}:
      +first = {Bool.not(Declared.has(name, more)) : Bool}
      +rest = {Declared.distinct(more) : Bool}
      +kept = {S.keys(A, S.zip(A, more, others)) : List<&2, String>}
      +absent = {zip.has(A, more, others, name,
        Bools.not_true(Declared.has(name, more), Bools.left(first, rest, once)))
        : {Declared.has(name, kept) == False{} : Bool}}
      %Equal.sym(Bool, Declared.has(name, kept), False{}, absent) :
        {Bool.and(Bool.not(_), Declared.distinct(kept)) == True{} : Bool}
      zip.once(A, more, others, Bools.right(first, rest, once))

# what was read, or another when it wasn't
def read.or(-A: Data, got: Check.Read<A>, other: A) -> A:
  match got:
    case Check.Good{value}:
      value
    case Check.Wrong{_}:
      other

# what a map read has each name once
def once.named(
  -A: Data,
  got: Check.Read<List<&2, A>>,
  +keys: List<&2, String>,
  +x: List<&2, S.Named.value(A)>,
  +once: {Declared.distinct(keys) == True{} : Bool},
  eq: {Check.named.values(A, keys, got) == Check.Good{x} : Check.Read<List<&2, S.Named.value(A)>>}
) -> {Declared.distinct(S.keys(A, x)) == True{} : Bool}:
  match got:
    case Check.Good{+values}:
      %Equal.cong(Check.Read<List<&2, S.Named.value(A)>>, List<&2, S.Named.value(A)>,
          read => read.or(List<&2, S.Named.value(A)>, read, []),
          Check.Good{S.zip(A, keys, values)}, Check.Good{x}, eq) :
        {Declared.distinct(S.keys(A, _)) == True{} : Bool}
      zip.once(A, keys, values, once)
    case Check.Wrong{+bad}:
      Empty.absurd({Declared.distinct(S.keys(A, x)) == True{} : Bool}, Bools.impossible(
        Equal.cong(Check.Read<List<&2, S.Named.value(A)>>, Bool, read => was(List<&2, S.Named.value(A)>, read),
          Check.Wrong{bad}, Check.Good{x}, eq)))

# what was read of a map, and that no repeat was told
def Parts(  # noqa: L001 only proofs read it
  A: Data,
  members: List<&2, Dict.Member()>,
  way: List<&2, Value.Json>,
  got: Check.Read<List<&2, A>>,
  errors: List<&2, Value.Json>,
  x: List<&2, S.Named.value(A)>
) -> Type:
  {Check.after(List<&2, S.Named.value(A)>, errors, Check.named.values(A, S.keys(Value.Json, members), got))
    == Check.Good{x} : Check.Read<List<&2, S.Named.value(A)>>}
    & {Check.doubled(Dict.twice(members), way) == [] : List<&2, Value.Json>}

# from what was read and that nothing was told beside it
def once.both(
  -A: Data,
  +members: List<&2, Dict.Member()>,
  +way: List<&2, Value.Json>,
  +got: Check.Read<List<&2, A>>,
  +at.errors: List<&2, Value.Json>,
  +x: List<&2, S.Named.value(A)>,
  parts: Parts(A, members, way, got, at.errors, x)
) -> {Declared.distinct(S.keys(A, x)) == True{} : Bool}:
  (read, silent) = parts
  once.named(A, got, S.keys(Value.Json, members), x,
    Facts.seconds.once(members, told.none(Dict.twice(members), way, silent)),
    after.good(List<&2, S.Named.value(A)>, at.errors,
      Check.named.values(A, S.keys(Value.Json, members), got), x, read))

# a map that is read has no name twice
def read_once(
  +of: S.Shape,
  +way: List<&2, Value.Json>,
  +value: Value.Json,
  +got: S.Of(S.Dict{of}),
  +read: {Check.read(S.Dict{of}, [Check.At{way, value}]) == Check.Good{[got]} : Check.Read<List<&2, S.Of(S.Dict{of})>>}
) -> {Declared.distinct(S.keys(S.Of(of), got)) == True{} : Bool}:
  +members = {Json.members(value) : List<&2, Dict.Member()>}
  +values = {Check.read(of, Check.entries(members, way)) : Check.Read<List<&2, S.Of(of)>>}
  +at = {Check.At{way, value} : Check.At}
  once.both(S.Of(of), members, way, values, Check.not.map(at), got,
    Strict.also_good(S.Of(S.Dict{of}),
      Check.after(S.Of(S.Dict{of}), Check.not.map(at),
        Check.named.values(S.Of(of), S.keys(Value.Json, members), values)),
      Check.doubled(Dict.twice(members), way), got,
      cons.good(S.Of(S.Dict{of}), Check.map(S.Of(of), at, members, values), got, read)))

# names and values that were taken apart are put together as they were
def zip_back(
  -A: Data,
  value: List<&2, S.Named.value(A)>
) -> {S.zip(A, S.keys(A, value), S.items(A, value)) == value : List<&2, S.Named.value(A)>}:
  match value:
    case Nil{}:
      {==}
    case Con{Tuple{+name, +one}, +more}:
      Equal.cong(List<&2, S.Named.value(A)>, List<&2, S.Named.value(A)>, xs => (name, one) <> xs,
        S.zip(A, S.keys(A, more), S.items(A, more)), more, zip_back(A, more))

# a map that is an object with no name twice, whose values were read
def map_good(
  -A: Data,
  +way: List<&2, Value.Json>,
  +json: Value.Json,
  +members: List<&2, Dict.Member()>,
  got: Check.Read<List<&2, A>>,
  +values: List<&2, A>,
  +object: {Check.not.map(Check.At{way, json}) == [] : List<&2, Value.Json>},
  +silent: {Check.doubled(Dict.twice(members), way) == [] : List<&2, Value.Json>},
  +read: {got == Check.Good{values} : Check.Read<List<&2, A>>}
) -> {Check.map(A, Check.At{way, json}, members, got)
  == Check.Good{S.zip(A, S.keys(Value.Json, members), values)} : Check.Read<List<&2, S.Named.value(A)>>}:
  +names = {S.keys(Value.Json, members) : List<&2, String>}
  +none = {[] : List<&2, Value.Json>}
  %Equal.sym(Check.Read<List<&2, A>>, got, Check.Good{values}, read) :
    {Check.map(A, Check.At{way, json}, members, _)
      == Check.Good{S.zip(A, names, values)} : Check.Read<List<&2, S.Named.value(A)>>}
  %Equal.sym(List<&2, Value.Json>, Check.not.map(Check.At{way, json}), none, object) :
    {Check.also(List<&2, S.Named.value(A)>, Check.after(List<&2, S.Named.value(A)>, _,
        Check.Good{S.zip(A, names, values)}), Check.doubled(Dict.twice(members), way))
      == Check.Good{S.zip(A, names, values)} : Check.Read<List<&2, S.Named.value(A)>>}
  %Equal.sym(List<&2, Value.Json>, Check.doubled(Dict.twice(members), way), none, silent) :
    {Check.also(List<&2, S.Named.value(A)>, Check.Good{S.zip(A, names, values)}, _)
      == Check.Good{S.zip(A, names, values)} : Check.Read<List<&2, S.Named.value(A)>>}
  {==}

# names that come once are told of by none
def silent(
  +members: List<&2, Dict.Member()>,
  +way: List<&2, Value.Json>,
  +once: {Declared.distinct(S.keys(Value.Json, members)) == True{} : Bool}
) -> {Check.doubled(Dict.twice(members), way) == [] : List<&2, Value.Json>}:
  Equal.cong(List<&2, Dict.Member()>, List<&2, Value.Json>, found => Check.doubled(found, way),
    Dict.twice(members), [], Facts.seconds.none(members, once))

# one more of each
def zip_whole.more(
  -A: Data,
  +name: String,
  +one: A,
  +names: List<&2, String>,
  +others: List<&2, A>,
  +zipped: List<&2, S.Named.value(A)>,
  later: {S.keys(A, zipped) == names : List<&2, String>} & {S.items(A, zipped) == others : List<&2, A>}
) -> {name <> S.keys(A, zipped) == name <> names : List<&2, String>}
  & {one <> S.items(A, zipped) == one <> others : List<&2, A>}:
  (keys, items) = later
  (Equal.cong(List<&2, String>, List<&2, String>, xs => name <> xs, S.keys(A, zipped), names, keys),
    Equal.cong(List<&2, A>, List<&2, A>, xs => one <> xs, S.items(A, zipped), others, items))

# there is a name for each value, when each member's value was read
def zip_whole(
  -A: Data,
  members: List<&2, Dict.Member()>,
  values: List<&2, A>,
  +way: List<&2, Value.Json>,
  +many: {Defs.as_many(A, Check.entries(members, way), values) == True{} : Bool}
) -> {S.keys(A, S.zip(A, S.keys(Value.Json, members), values)) == S.keys(Value.Json, members) : List<&2, String>}
  & {S.items(A, S.zip(A, S.keys(Value.Json, members), values)) == values : List<&2, A>}:
  match members values:
    case Nil{} Nil{}:
      ({==}, {==})
    case Con{Tuple{+name, _}, +more} Con{+one, +others}:
      zip_whole.more(A, name, one, S.keys(Value.Json, more), others,
        S.zip(A, S.keys(Value.Json, more), others), zip_whole(A, more, others, way, many))
    case Nil{} Con{+one, +others}:
      Empty.absurd({S.keys(A, []) == [] : List<&2, String>} & {S.items(A, []) == one <> others : List<&2, A>},
        Bools.impossible(many))
    case Con{Tuple{+name, +value}, +more} Nil{}:
      Empty.absurd({S.keys(A, []) == name <> S.keys(Value.Json, more) : List<&2, String>}
        & {S.items(A, []) == [] : List<&2, A>}, Bools.impossible(many))

# the members of an object made of names and values
def paired.go(
  names: List<&2, String>,
  values: List<&2, Value.Json>,
  +acc: List<&2, Value.Member()>
) -> {Value.members.go(S.paired(names, values), acc)
  == List.reverse.go(&2, Value.Member(), S.zip(Value.Json, names, values), acc) : List<&2, Value.Member()>}:
  match names values:
    case Con{+name, +more} Con{+value, +others}:
      paired.go(more, others, (name, value) <> acc)
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}

# turned twice, a list is as it was, and nothing more after it
def turned.twice(
  -A: Data,
  xs: List<&2, A>,
  +acc: List<&2, A>
) -> {List.reverse.go(&2, A, List.reverse.go(&2, A, xs, acc), [])
  == List.reverse.go(&2, A, acc, xs) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +more}:
      turned.twice(A, more, x <> acc)

# are those, in order
def paired_members(
  +names: List<&2, String>,
  +values: List<&2, Value.Json>
) -> {Json.members(Value.JObj{S.paired(names, values)}) == S.zip(Value.Json, names, values)
  : List<&2, Value.Member()>}:
  +zipped = {S.zip(Value.Json, names, values) : List<&2, Value.Member()>}
  %Equal.sym(List<&2, Value.Member()>, Value.members.go(S.paired(names, values), []),
      List.reverse.go(&2, Value.Member(), zipped, []), paired.go(names, values, [])) :
    {List.reverse(&2, Value.Member(), _) == zipped : List<&2, Value.Member()>}
  turned.twice(Value.Member(), zipped, [])
