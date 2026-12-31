# The members of an object whose names are not known beforehand: which of them
# come twice. Up to 16 members, each name is compared with those before it; more
# are looked up in a set (names.bend), so that the time is by the length of what
# was sent, however many members that is.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./names.bend as Names
import ./declared.bend as Declared

# a member
def Member() -> Data:
  Value.Member()

# --- by comparing names ---

# what has been passed: the names met, those told of, and the members found to
# be the second of their name, the last first
type Passed is Data:
  Passed{met: List<&2, String>, told: List<&2, String>, found: List<&2, Member()>}

# one member passed, once it is known whether its name was met and told of
def passed.on(
  met: Bool,
  told: Bool,
  +name: String,
  value: Value.Json,
  before: Passed
) -> Passed:
  match met told before:
    case False{} _ Passed{names, done, found}:
      Passed{name <> names, done, found}
    case True{} True{} Passed{names, done, found}:
      Passed{name <> names, name <> done, found}
    case True{} False{} Passed{names, done, found}:
      Passed{name <> names, name <> done, (name, value) <> found}

# one member passed
def passed(member: Member(), +before: Passed) -> Passed:
  match member before:
    case Tuple{+name, value} Passed{+met, +told, found}:
      passed.on(Declared.has(name, met), Declared.has(name, told), name, value, before)

# the second member of every name that comes more than once, in their order,
# found by comparing each name with those before it
def plain(members: List<&2, Member()>, before: Passed) -> List<&2, Member()>:
  match members:
    case Nil{}:
      match before:
        case Passed{_, _, found}:
          List.reverse(&2, Member(), found)
    case Con{member, more}:
      plain(more, passed(member, before))

# --- by a set of names ---

# `Passed`, with sets for the lists of names
type Kept is Data:
  Kept{met: Names.Names, told: Names.Names, found: List<&2, Member()>}

# a member of a name that was met before: told of when it is the second
def again(
  got: Names.Added(),
  met: Names.Names,
  +name: String,
  value: Value.Json,
  +found: List<&2, Member()>
) -> Kept:
  match got:
    case Tuple{had, told}:
      Kept{met, told, Bool.pick(List<&2, Member()>, had, found, (name, value) <> found)}

# one member kept, by whether its name was met
def kept.on(
  got: Names.Added(),
  told: Names.Names,
  +name: String,
  value: Value.Json,
  found: List<&2, Member()>
) -> Kept:
  match got:
    case Tuple{had, met}:
      match had:
        case True{}:
          again(Names.add(told, name), met, name, value, found)
        case False{}:
          Kept{met, told, found}

# one member kept
def kept(member: Member(), before: Kept) -> Kept:
  match member before:
    case Tuple{+name, value} Kept{met, told, found}:
      kept.on(Names.add(met, name), told, name, value, found)

# the same members as `plain`'s, found with sets
def quick(members: List<&2, Member()>, before: Kept) -> List<&2, Member()>:
  match members:
    case Nil{}:
      match before:
        case Kept{_, _, found}:
          List.reverse(&2, Member(), found)
    case Con{member, more}:
      quick(more, kept(member, before))

# --- either ---

# whether there are more members than so many
def more_than(count: Nat, members: List<&2, Member()>) -> Bool:
  match count members:
    case _ Nil{}:
      False{}
    case 0n Con{_, _}:
      True{}
    case 1n+less Con{_, more}:
      more_than(less, more)

# by whether they are many
def twice.on(many: Bool, members: List<&2, Member()>) -> List<&2, Member()>:
  match many:
    case True{}:
      quick(members, Kept{Names.Tip{}, Names.Tip{}, Nil{}})
    case False{}:
      plain(members, Passed{Nil{}, Nil{}, Nil{}})

# the second member of every name that comes more than once, in their order
def twice(+members: List<&2, Member()>) -> List<&2, Member()>:
  twice.on(more_than(16n, members), members)
