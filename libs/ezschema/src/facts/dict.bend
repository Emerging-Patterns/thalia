# The repeats that dict.bend finds with sets are those that comparing names
# finds, and there is none exactly when no name comes twice.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ../declared.bend as Declared
import ../dict.bend as Dict
import ../names.bend as Names
import ../shape.bend as S
import ./bools.bend as Bools
import ./text.bend as Text
import ./names.bend as SetF

# the set that these names were put in
def built(names: List<&2, String>) -> Names.Names:  # noqa: L001 only proofs read it
  match names:
    case Nil{}:
      Names.Tip{}
    case Con{name, more}:
      SetF.with(name, built(more))

# it holds them, and no other
def built.has(
  names: List<&2, String>,
  +sought: String
) -> {SetF.has(sought, built(names)) == Declared.has(sought, names) : Bool}:
  match names:
    case Nil{}:
      SetF.nothing(sought)
    case Con{+name, +more}:
      %Equal.sym(Bool, SetF.has(sought, SetF.with(name, built(more))),
          Bool.or(String.eq(sought, name), SetF.has(sought, built(more))), SetF.with.has(name, sought, built(more))) :
        {_ == Bool.or(String.eq(sought, name), Declared.has(sought, more)) : Bool}
      Equal.cong(Bool, Bool, xx => Bool.or(String.eq(sought, name), xx), SetF.has(sought, built(more)),
        Declared.has(sought, more), built.has(more, sought))

# what `quick` and `plain` answer from the same lists
def Same(  # noqa: L001 only proofs read it
  members: List<&2, Dict.Member()>,
  +names: List<&2, String>,
  +done: List<&2, String>,
  +found: List<&2, Dict.Member()>
) -> Type:
  {Dict.quick(members, Dict.Kept{built(names), built(done), found})
    == Dict.plain(members, Dict.Passed{names, done, found}) : List<&2, Dict.Member()>}

# the same of these members, whatever the lists so far
def Later(members: List<&2, Dict.Member()>) -> Type:  # noqa: L001 only proofs read it
  @+seen: List<&2, String> -> @+said: List<&2, String> -> @+got: List<&2, Dict.Member()> ->
    Same(members, seen, said, got)

# a second member of a name, by whether the name was told of
def again.same(
  told: Bool,
  +more: List<&2, Dict.Member()>,
  +name: String,
  +value: Value.Json,
  +names: List<&2, String>,
  +done: List<&2, String>,
  +found: List<&2, Dict.Member()>,
  next: Later(more)
) -> {Dict.quick(more, Dict.Kept{built(name <> names), built(name <> done),
    Bool.pick(List<&2, Dict.Member()>, told, found, (name, value) <> found)})
  == Dict.plain(more, Dict.passed.on(True{}, told, name, value, Dict.Passed{names, done, found}))
  : List<&2, Dict.Member()>}:
  match told:
    case True{}:
      next(name <> names, name <> done, found)
    case False{}:
      next(name <> names, name <> done, (name, value) <> found)

# a member, by whether its name was met
def kept.same(
  met: Bool,
  +more: List<&2, Dict.Member()>,
  +name: String,
  +value: Value.Json,
  +names: List<&2, String>,
  +done: List<&2, String>,
  +found: List<&2, Dict.Member()>,
  next: Later(more)
) -> {Dict.quick(more, Dict.kept.on((met, built(name <> names)), built(done), name, value, found))
  == Dict.plain(more, Dict.passed.on(met, Declared.has(name, done), name, value, Dict.Passed{names, done, found}))
  : List<&2, Dict.Member()>}:
  match met:
    case True{}:
      %Equal.sym(Names.Added(), Names.add(built(done), name), (SetF.has(name, built(done)), built(name <> done)),
          SetF.add.spec(built(done), name)) :
        {Dict.quick(more, Dict.again(_, built(name <> names), name, value, found))
          == Dict.plain(more, Dict.passed.on(True{}, Declared.has(name, done), name, value,
            Dict.Passed{names, done, found})) : List<&2, Dict.Member()>}
      %Equal.sym(Bool, SetF.has(name, built(done)), Declared.has(name, done), built.has(done, name)) :
        {Dict.quick(more, Dict.Kept{built(name <> names), built(name <> done),
            Bool.pick(List<&2, Dict.Member()>, _, found, (name, value) <> found)})
          == Dict.plain(more, Dict.passed.on(True{}, Declared.has(name, done), name, value,
            Dict.Passed{names, done, found})) : List<&2, Dict.Member()>}
      again.same(Declared.has(name, done), more, name, value, names, done, found, next)
    case False{}:
      next(name <> names, done, found)

# the sets find what comparing finds
def quick.same(
  members: List<&2, Dict.Member()>,
  +names: List<&2, String>,
  +done: List<&2, String>,
  +found: List<&2, Dict.Member()>
) -> Same(members, names, done, found):
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{+name, +value}, +more}:
      %Equal.sym(Names.Added(), Names.add(built(names), name), (SetF.has(name, built(names)), built(name <> names)),
          SetF.add.spec(built(names), name)) :
        {Dict.quick(more, Dict.kept.on(_, built(done), name, value, found))
          == Dict.plain(more, Dict.passed.on(Declared.has(name, names), Declared.has(name, done), name, value,
            Dict.Passed{names, done, found})) : List<&2, Dict.Member()>}
      %Equal.sym(Bool, SetF.has(name, built(names)), Declared.has(name, names), built.has(names, name)) :
        {Dict.quick(more, Dict.kept.on((_, built(name <> names)), built(done), name, value, found))
          == Dict.plain(more, Dict.passed.on(Declared.has(name, names), Declared.has(name, done), name, value,
            Dict.Passed{names, done, found})) : List<&2, Dict.Member()>}
      kept.same(Declared.has(name, names), more, name, value, names, done, found,
        seen => said => got => quick.same(more, seen, said, got))

# the members that comparing names finds: the second of each name
def seconds(members: List<&2, Dict.Member()>) -> List<&2, Dict.Member()>:  # noqa: L001 only proofs read it
  Dict.plain(members, Dict.Passed{[], [], []})

# whether they are many or few, `twice` gives them
def twice.is(
  many: Bool,
  +members: List<&2, Dict.Member()>
) -> {Dict.twice.on(many, members) == seconds(members) : List<&2, Dict.Member()>}:
  match many:
    case True{}:
      quick.same(members, [], [], [])
    case False{}:
      {==}

# `twice` is what comparing names finds
def twice.spec(
  +members: List<&2, Dict.Member()>
) -> {Dict.twice(members) == seconds(members) : List<&2, Dict.Member()>}:
  twice.is(Dict.more_than(16n, members), members)

# --- none exactly when no name comes twice ---

# whether none of these names is among those
def clear(keys: List<&2, String>, +names: List<&2, String>) -> Bool:  # noqa: L001 only proofs read it
  match keys:
    case Nil{}:
      True{}
    case Con{key, more}:
      Bool.and(Bool.not(Declared.has(key, names)), clear(more, names))

# equal either way round
def eq.sym.on(
  one: Bool,
  two: Bool,
  +a: String,
  +b: String,
  +e1: {String.eq(a, b) == one : Bool},
  +e2: {String.eq(b, a) == two : Bool}
) -> {one == two : Bool}:
  match one two:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Equal.trans(Bool, True{}, String.eq(b, a), False{},
        %Text.text_equal(a, b, e1) : {True{} == String.eq(_, a) : Bool}
        Equal.sym(Bool, String.eq(a, a), True{}, Text.text_same(a)), e2)
    case False{} True{}:
      Equal.trans(Bool, False{}, String.eq(a, b), True{}, Equal.sym(Bool, String.eq(a, b), False{}, e1),
        %Text.text_equal(b, a, e2) : {String.eq(_, b) == True{} : Bool}
        Text.text_same(b))

# `String.eq` is symmetric
def eq.sym(+a: String, +b: String) -> {String.eq(a, b) == String.eq(b, a) : Bool}:
  eq.sym.on(String.eq(a, b), String.eq(b, a), a, b, {==}, {==})

# names clear of some stay clear with one more that they don't have
def clear.more(
  keys: List<&2, String>,
  +name: String,
  +names: List<&2, String>,
  +absent: {Declared.has(name, keys) == False{} : Bool},
  +clears: {clear(keys, names) == True{} : Bool}
) -> {clear(keys, name <> names) == True{} : Bool}:
  match keys:
    case Nil{}:
      {==}
    case Con{+key, +more}:
      +here = {Bool.not(Declared.has(key, names)) : Bool}
      +rest = {clear(more, names) : Bool}
      +one = {Equal.trans(Bool, String.eq(key, name), String.eq(name, key), False{}, eq.sym(key, name),
        Bools.neither_left(String.eq(name, key), Declared.has(name, more), absent))
        : {String.eq(key, name) == False{} : Bool}}
      %Equal.sym(Bool, String.eq(key, name), False{}, one) :
        {Bool.and(Bool.not(Bool.or(_, Declared.has(key, names))), clear(more, name <> names)) == True{} : Bool}
      Bools.both(here, clear(more, name <> names), Bools.left(here, rest, clears),
        clear.more(more, name, names, Bools.neither_right(String.eq(name, key), Declared.has(name, more), absent),
          Bools.right(here, rest, clears)))

# names that come once, none met before, leave what was found
def plain.clear(
  members: List<&2, Dict.Member()>,
  +names: List<&2, String>,
  +done: List<&2, String>,
  +found: List<&2, Dict.Member()>,
  +once: {Declared.distinct(S.keys(Value.Json, members)) == True{} : Bool},
  +clears: {clear(S.keys(Value.Json, members), names) == True{} : Bool}
) -> {Dict.plain(members, Dict.Passed{names, done, found}) == List.reverse(&2, Dict.Member(), found)
  : List<&2, Dict.Member()>}:
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{+name, +value}, +more}:
      +keys = {S.keys(Value.Json, more) : List<&2, String>}
      +first = {Bool.not(Declared.has(name, keys)) : Bool}
      +others = {Declared.distinct(keys) : Bool}
      +here = {Bool.not(Declared.has(name, names)) : Bool}
      +rest = {clear(keys, names) : Bool}
      +absent = {Bools.not_true(Declared.has(name, keys), Bools.left(first, others, once))
        : {Declared.has(name, keys) == False{} : Bool}}
      +unmet = {Bools.not_true(Declared.has(name, names), Bools.left(here, rest, clears))
        : {Declared.has(name, names) == False{} : Bool}}
      %Equal.sym(Bool, Declared.has(name, names), False{}, unmet) :
        {Dict.plain(more, Dict.passed.on(_, Declared.has(name, done), name, value, Dict.Passed{names, done, found}))
          == List.reverse(&2, Dict.Member(), found) : List<&2, Dict.Member()>}
      plain.clear(more, name <> names, done, found, Bools.right(first, others, once),
        clear.more(keys, name, names, absent, Bools.right(here, rest, clears)))

# no name is met before the first
def clear.start(keys: List<&2, String>) -> {clear(keys, []) == True{} : Bool}:
  match keys:
    case Nil{}:
      {==}
    case Con{_, more}:
      clear.start(more)

# so names that come once have no second
def seconds.none(
  +members: List<&2, Dict.Member()>,
  +once: {Declared.distinct(S.keys(Value.Json, members)) == True{} : Bool}
) -> {Dict.twice(members) == [] : List<&2, Dict.Member()>}:
  Equal.trans(List<&2, Dict.Member()>, Dict.twice(members), seconds(members), [], twice.spec(members),
    plain.clear(members, [], [], [], once, clear.start(S.keys(Value.Json, members))))

# whether a list has nothing
def is_empty(-A: Data, xs: List<&2, A>) -> Bool:  # noqa: L001 only proofs read it
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# a list turned onto a list that has something has something
def turned(  # noqa: L001 only proofs read it
  -A: Data,
  xs: List<&2, A>,
  head: A,
  tail: List<&2, A>,
  eq: {List.reverse.go(&2, A, xs, head <> tail) == [] : List<&2, A>}
) -> Empty:
  match xs:
    case Nil{}:
      %eq : Bool.pick(Type, is_empty(A, _), Empty, Unit)
      Unit{}
    case Con{x, more}:
      turned(A, more, x, head <> tail, eq)

# the first name, and what is so of those after it
def clear.less.on(
  +key: String,
  +more: List<&2, String>,
  +name: String,
  +names: List<&2, String>,
  +here: {Declared.has(key, names) == False{} : Bool},
  +differs: {String.eq(name, key) == False{} : Bool},
  later: {clear(more, names) == True{} : Bool} & {Declared.has(name, more) == False{} : Bool}
) -> {clear(key <> more, names) == True{} : Bool} & {Declared.has(name, key <> more) == False{} : Bool}:
  (clears, absent) = later
  (%Equal.sym(Bool, Declared.has(key, names), False{}, here) :
      {Bool.and(Bool.not(_), clear(more, names)) == True{} : Bool}
    clears,
    %Equal.sym(Bool, String.eq(name, key), False{}, differs) :
      {Bool.or(_, Declared.has(name, more)) == False{} : Bool}
    absent)

# clear of more names is clear of fewer, and the one more is not among them
def clear.less(
  keys: List<&2, String>,
  +name: String,
  +names: List<&2, String>,
  +clears: {clear(keys, name <> names) == True{} : Bool}
) -> {clear(keys, names) == True{} : Bool} & {Declared.has(name, keys) == False{} : Bool}:
  match keys:
    case Nil{}:
      ({==}, {==})
    case Con{+key, +more}:
      +one = {Bool.not(Bool.or(String.eq(key, name), Declared.has(key, names))) : Bool}
      +rest = {clear(more, name <> names) : Bool}
      +neither = {Bools.not_true(Bool.or(String.eq(key, name), Declared.has(key, names)),
        Bools.left(one, rest, clears))
        : {Bool.or(String.eq(key, name), Declared.has(key, names)) == False{} : Bool}}
      +here = {Bools.neither_right(String.eq(key, name), Declared.has(key, names), neither)
        : {Declared.has(key, names) == False{} : Bool}}
      +not_it = {Equal.trans(Bool, String.eq(name, key), String.eq(key, name), False{}, eq.sym(name, key),
        Bools.neither_left(String.eq(key, name), Declared.has(key, names), neither))
        : {String.eq(name, key) == False{} : Bool}}
      clear.less.on(key, more, name, names, here, not_it, clear.less(more, name, names, Bools.right(one, rest, clears)))

# put together
def plain.once.both(
  +keys: List<&2, String>,
  +name: String,
  +names: List<&2, String>,
  +unmet: {Declared.has(name, names) == False{} : Bool},
  +once: {Declared.distinct(keys) == True{} : Bool},
  got: {clear(keys, names) == True{} : Bool} & {Declared.has(name, keys) == False{} : Bool}
) -> {Declared.distinct(name <> keys) == True{} : Bool} & {clear(name <> keys, names) == True{} : Bool}:
  (clears, absent) = got
  (%Equal.sym(Bool, Declared.has(name, keys), False{}, absent) :
      {Bool.and(Bool.not(_), Declared.distinct(keys)) == True{} : Bool}
    once,
    %Equal.sym(Bool, Declared.has(name, names), False{}, unmet) :
      {Bool.and(Bool.not(_), clear(keys, names)) == True{} : Bool}
    clears)

# the first name before the others
def plain.once.rest(
  +keys: List<&2, String>,
  +name: String,
  +names: List<&2, String>,
  +unmet: {Declared.has(name, names) == False{} : Bool},
  later: {Declared.distinct(keys) == True{} : Bool} & {clear(keys, name <> names) == True{} : Bool}
) -> {Declared.distinct(name <> keys) == True{} : Bool} & {clear(name <> keys, names) == True{} : Bool}:
  (once, clears) = later
  plain.once.both(keys, name, names, unmet, once, clear.less(keys, name, names, clears))

# whether something was found
def full(before: Dict.Passed) -> Bool:  # noqa: L001 only proofs read it
  match before:
    case Dict.Passed{_, _, found}:
      Bool.not(is_empty(Dict.Member(), found))

# one member more leaves something found
def passed.full(
  met: Bool,
  told: Bool,
  +name: String,
  +value: Value.Json,
  before: Dict.Passed,
  eq: {full(before) == True{} : Bool}
) -> {full(Dict.passed.on(met, told, name, value, before)) == True{} : Bool}:
  match met told before:
    case False{} _ Dict.Passed{_, _, _}:
      eq
    case True{} True{} Dict.Passed{_, _, _}:
      eq
    case True{} False{} Dict.Passed{_, _, _}:
      {==}

# the next member leaves something found
def member.full(
  member: Dict.Member(),
  +before: Dict.Passed,
  eq: {full(before) == True{} : Bool}
) -> {full(Dict.passed(member, before)) == True{} : Bool}:
  match member before:
    case Tuple{+name, +value} Dict.Passed{+names, +done, +found}:
      passed.full(Declared.has(name, names), Declared.has(name, done), name, value,
        Dict.Passed{names, done, found}, eq)

# with something found, comparing doesn't end with nothing
def plain.ended(
  before: Dict.Passed,
  full_is: {full(before) == True{} : Bool},
  none: {Dict.plain([], before) == [] : List<&2, Dict.Member()>}
) -> Empty:
  match before:
    case Dict.Passed{_, _, found}:
      match found:
        case Nil{}:
          Bools.impossible(full_is)
        case Con{head, tail}:
          turned(Dict.Member(), tail, head, [], none)

# what was found is kept
def plain.kept(
  members: List<&2, Dict.Member()>,
  +before: Dict.Passed,
  full_is: {full(before) == True{} : Bool},
  none: {Dict.plain(members, before) == [] : List<&2, Dict.Member()>}
) -> Empty:
  match members:
    case Nil{}:
      plain.ended(before, full_is, none)
    case Con{+member, more}:
      plain.kept(more, Dict.passed(member, before), member.full(member, before, full_is), none)

# what finding nothing among these members says, after these names
def Once(members: List<&2, Dict.Member()>, names: List<&2, String>) -> Type:  # noqa: L001 only proofs read it
  @clean: {Dict.plain(members, Dict.Passed{names, [], []}) == [] : List<&2, Dict.Member()>} ->
    {Declared.distinct(S.keys(Value.Json, members)) == True{} : Bool}
    & {clear(S.keys(Value.Json, members), names) == True{} : Bool}

# the lists after the first member, by whether its name was met
def met.first(met: Bool, name: String, value: Value.Json, names: List<&2, String>) -> Dict.Passed:
  Dict.passed.on(met, False{}, name, value, Dict.Passed{names, [], []})

# by whether the first name was met
def plain.once.on(
  met: Bool,
  +more: List<&2, Dict.Member()>,
  +name: String,
  +value: Value.Json,
  +names: List<&2, String>,
  +eq: {Declared.has(name, names) == met : Bool},
  +none: {Dict.plain(more, met.first(met, name, value, names)) == [] : List<&2, Dict.Member()>},
  next: Once(more, name <> names)
) -> {Declared.distinct(name <> S.keys(Value.Json, more)) == True{} : Bool}
  & {clear(name <> S.keys(Value.Json, more), names) == True{} : Bool}:
  match met:
    case True{}:
      Empty.absurd({Declared.distinct(name <> S.keys(Value.Json, more)) == True{} : Bool}
        & {clear(name <> S.keys(Value.Json, more), names) == True{} : Bool},
        plain.kept(more, Dict.Passed{name <> names, [name], [(name, value)]}, {==}, none))
    case False{}:
      plain.once.rest(S.keys(Value.Json, more), name, names, eq, next(none))

# with no second found, no name comes twice and none was met before
def plain.once(
  members: List<&2, Dict.Member()>,
  +names: List<&2, String>,
  +none: {Dict.plain(members, Dict.Passed{names, [], []}) == [] : List<&2, Dict.Member()>}
) -> {Declared.distinct(S.keys(Value.Json, members)) == True{} : Bool}
  & {clear(S.keys(Value.Json, members), names) == True{} : Bool}:
  match members:
    case Nil{}:
      ({==}, {==})
    case Con{Tuple{+name, +value}, +more}:
      plain.once.on(Declared.has(name, names), more, name, value, names, {==}, none,
        clean => plain.once(more, name <> names, clean))

# the first of the pair
def plain.distinct(
  +keys: List<&2, String>,
  got: {Declared.distinct(keys) == True{} : Bool} & {clear(keys, []) == True{} : Bool}
) -> {Declared.distinct(keys) == True{} : Bool}:
  (once, _) = got
  once

# and names that have no second come once
def seconds.once(
  +members: List<&2, Dict.Member()>,
  +none: {Dict.twice(members) == [] : List<&2, Dict.Member()>}
) -> {Declared.distinct(S.keys(Value.Json, members)) == True{} : Bool}:
  plain.distinct(S.keys(Value.Json, members), plain.once(members, [],
    Equal.trans(List<&2, Dict.Member()>, seconds(members), Dict.twice(members), [],
      Equal.sym(List<&2, Dict.Member()>, Dict.twice(members), seconds(members), twice.spec(members)), none)))
