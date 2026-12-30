# What an object of members holds, some of which may have the same name.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ../declared.bend as Declared
import ../object.bend as Object
import ./defs/objects.bend as Defs
import ./bools.bend as Bools
import ./cells.bend as Cells
import ./text.bend as Text

# a value, unless its name has been
def unless(had: Bool, value: Maybe<&2, Value.Json>) -> Maybe<&2, Value.Json>:  # noqa: L001 only proofs read it
  Bool.pick(Maybe<&2, Value.Json>, had, None{}, value)

# a member of another name before others
law cell_other:
  for +before: Bool
  for +other: String
  for +name: String
  for +value: Value.Json
  for +had: List<&2, String>
  for +rest: Value.Json
  for +first: Maybe<&2, Value.Json>
  for +differ: {String.eq(other, name) == False{} : Bool}
  for +later: {Cells.lookup(rest, name)
    == unless(Declared.has(name, had), first) : Maybe<&2, Value.Json>}
  {Cells.lookup(Object.cell(before, other, value, rest), name)
    == unless(Declared.has(name, had), first) : Maybe<&2, Value.Json>}

# by the cases of before, with Cells.member_past
def cell_other(before, other, name, value, had, rest, first, differ, later):
  match before:
    case True{}:
      later
    case False{}:
      Equal.trans(Maybe<&2, Value.Json>,
        Cells.lookup(Value.JPair{other, value, rest}, name),
        Cells.lookup(rest, name), unless(Declared.has(name, had), first),
        Cells.member_past(other, value, rest, name, differ), later)

# one more member before others, once it is named whether its name has been and
# whether it is the one looked for
law cell_first:
  for +before: Bool
  for +same: Bool
  for +other: String
  for +name: String
  for +value: Value.Json
  for +had: List<&2, String>
  for +rest: Value.Json
  for +first: Maybe<&2, Value.Json>
  for +e1: {Declared.has(other, had) == before : Bool}
  for +e2: {String.eq(other, name) == same : Bool}
  for +turned: {String.eq(name, other) == same : Bool}
  for +later: {Cells.lookup(rest, name)
    == unless(Bool.or(same, Declared.has(name, had)), first)
    : Maybe<&2, Value.Json>}
  {Cells.lookup(Object.cell(before, other, value, rest), name)
    == unless(Declared.has(name, had),
      Bool.pick(Maybe<&2, Value.Json>, same, Some{value}, first))
    : Maybe<&2, Value.Json>}

# by the cases of before and same, with cell_other, Text.text_equal and
# Cells.member_here
def cell_first(
  before,
  same,
  other,
  name,
  value,
  had,
  rest,
  first,
  e1,
  e2,
  turned,
  later
):
  match before same:
    case _ False{}:
      cell_other(before, other, name, value, had, rest, first, e2, later)
    case True{} True{}:
      %Equal.sym(Bool, Declared.has(name, had), True{},
        Equal.trans(Bool, Declared.has(name, had), Declared.has(other, had),
          True{}, Equal.cong(String, Bool, xx => Declared.has(xx, had), name,
            other, Text.text_equal(name, other, turned)), e1)) :
        {Cells.lookup(rest, name) == unless(_, Some{value})
          : Maybe<&2, Value.Json>}
      later
    case False{} True{}:
      %Equal.sym(Bool, Declared.has(name, had), False{},
        Equal.trans(Bool, Declared.has(name, had), Declared.has(other, had),
          False{}, Equal.cong(String, Bool, xx => Declared.has(xx, had), name,
            other, Text.text_equal(name, other, turned)), e1)) :
        {Cells.lookup(Value.JPair{other, value, rest}, name)
          == unless(_, Some{value}) : Maybe<&2, Value.Json>}
      %Equal.sym(String, name, other, Text.text_equal(name, other, turned)) :
        {Cells.lookup(Value.JPair{other, value, rest}, _) == Some{value}
          : Maybe<&2, Value.Json>}
      Cells.member_here(other, value, rest)

# of no members there is none either way
law none_either:
  for +had: Bool
  {None{} == unless(had, None{}) : Maybe<&2, Value.Json>}

# by the cases of had
def none_either(had):
  match had:
    case True{}:
      {==}
    case False{}:
      {==}

# an object has the first value of a name, unless there has been one
law cells_first:
  for +members: List<&2, Object.Member()>
  for +had: List<&2, String>
  for +name: String
  {Cells.lookup(Object.cells(members, had), name)
    == unless(Declared.has(name, had), Defs.first_of(members, name))
    : Maybe<&2, Value.Json>}

# by induction on members
def cells_first(members, had, name):
  match members:
    case Nil{}:
      none_either(Declared.has(name, had))
    case Con{Tuple{+other, +value}, +more}:
      +turned = Text.same_back(name, other)
      cell_first(Declared.has(other, had), String.eq(other, name), other, name,
        value, had, Object.cells(more, other <> had), Defs.first_of(more, name),
        {==}, {==}, turned, Equal.trans(Maybe<&2, Value.Json>,
          Cells.lookup(Object.cells(more, other <> had), name),
          unless(Bool.or(String.eq(name, other), Declared.has(name, had)),
            Defs.first_of(more, name)),
          unless(Bool.or(String.eq(other, name), Declared.has(name, had)),
            Defs.first_of(more, name)),
          cells_first(more, other <> had, name),
          Equal.cong(Bool, Maybe<&2, Value.Json>,
            xx => unless(Bool.or(xx, Declared.has(name, had)),
              Defs.first_of(more, name)), String.eq(name, other),
            String.eq(other, name), turned)))

# an object has the first value of each name
law object_first:
  for +members: List<&2, Object.Member()>
  for +name: String
  {Cells.lookup(Object.cells(members, Nil{}), name) == Defs.first_of(members, name)
    : Maybe<&2, Value.Json>}

# from cells_first
def object_first(members, name):
  cells_first(members, Nil{}, name)

# --- names ---

# a name that has been isn't that of a member that hasn't
law cell_new.at:
  for +same: Bool
  for +other: String
  for +name: String
  for +had: List<&2, String>
  for +more: List<&2, String>
  for +e2: {String.eq(name, other) == same : Bool}
  for +e1: {Declared.has(other, had) == False{} : Bool}
  for +has: {Declared.has(name, had) == True{} : Bool}
  for +ih: {Declared.has(name, more) == False{} : Bool}
  {Bool.or(same, Declared.has(name, more)) == False{} : Bool}

def cell_new.at(same, other, name, had, more, e2, e1, has, ih):
  match same:
    case False{}:
      ih
    case True{}:
      Equal.trans(Bool, True{}, Declared.has(name, had), False{},
        Equal.sym(Bool, Declared.has(name, had), True{}, has),
        Equal.trans(Bool, Declared.has(name, had), Declared.has(other, had),
          False{}, Equal.cong(String, Bool, xx => Declared.has(xx, had), name,
            other, Text.text_equal(name, other, e2)), e1))

# one more member is of a name that hasn't been
law cell_new:
  for +before: Bool
  for +other: String
  for +name: String
  for +value: Value.Json
  for +had: List<&2, String>
  for +rest: Value.Json
  for +e1: {Declared.has(other, had) == before : Bool}
  for +has: {Declared.has(name, had) == True{} : Bool}
  for +ih: {Declared.has(name, Defs.names(rest)) == False{} : Bool}
  {Declared.has(name, Defs.names(Object.cell(before, other, value, rest)))
    == False{} : Bool}

# by the cases of before, with cell_new.at
def cell_new(before, other, name, value, had, rest, e1, has, ih):
  match before:
    case True{}:
      ih
    case False{}:
      cell_new.at(String.eq(name, other), other, name, had, Defs.names(rest),
        {==}, e1, has, ih)

# the names that have been don't come again
law cells_new:
  for +members: List<&2, Object.Member()>
  for +had: List<&2, String>
  for +name: String
  for +has: {Declared.has(name, had) == True{} : Bool}
  {Declared.has(name, Defs.names(Object.cells(members, had))) == False{} : Bool}

# by induction on members
def cells_new(members, had, name, has):
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{+other, +value}, +more}:
      cell_new(Declared.has(other, had), other, name, value, had,
        Object.cells(more, other <> had), {==}, has,
        cells_new(more, other <> had, name,
          Bools.or_right(String.eq(name, other), Declared.has(name, had), has)))

# one more member leaves the names different
law cell_once:
  for +before: Bool
  for +other: String
  for +value: Value.Json
  for +rest: Value.Json
  for +new: {Declared.has(other, Defs.names(rest)) == False{} : Bool}
  for +ih: {Declared.distinct(Defs.names(rest)) == True{} : Bool}
  {Declared.distinct(Defs.names(Object.cell(before, other, value, rest))) == True{}
    : Bool}

# by the cases of before
def cell_once(before, other, value, rest, new, ih):
  match before:
    case True{}:
      ih
    case False{}:
      %Equal.sym(Bool, Declared.has(other, Defs.names(rest)), False{}, new) :
        {Bool.and(Bool.not(_), Declared.distinct(Defs.names(rest))) == True{}
          : Bool}
      ih

# no name comes twice
law cells_once:
  for +members: List<&2, Object.Member()>
  for +had: List<&2, String>
  {Declared.distinct(Defs.names(Object.cells(members, had))) == True{} : Bool}

# by induction on members
def cells_once(members, had):
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{+other, +value}, +more}:
      cell_once(Declared.has(other, had), other, value,
        Object.cells(more, other <> had),
        cells_new(more, other <> had, other, Bools.or_left(
          String.eq(other, other), Declared.has(other, had),
          Text.text_same(other))),
        cells_once(more, other <> had))
