# What the arrays and objects of ezjson hold, a cell at a time.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/lazy.bend as Lazy
import ezjson@1.14.0.0/src/value.bend as Value
import ../check.bend as Check
import ./text.bend as Text

# --- arrays ---

# a list as the cells of an array
def cells(values: List<&2, Value.Json>) -> Value.Json:  # noqa: L001 only proofs read it
  match values:
    case Nil{}:
      Value.JNil{}
    case Con{value, more}:
      Value.JCons{value, cells(more)}

# ezjson turns an array around twice (from ezjson)
law turned:
  for values: List<&2, Value.Json>
  for acc: Value.Json
  {Value.reverse(Value.arr.go(values, acc), Value.JNil{})
    == Value.reverse(acc, cells(values)) : Value.Json}

# by induction on values
def turned(values, acc):
  match values:
    case Nil{}:
      {==}
    case Con{value, more}:
      turned(more, Value.JCons{value, acc})

# and once more to read it
law read_turned:
  for values: List<&2, Value.Json>
  for acc: List<&2, Value.Json>
  {List.reverse.go(&2, Value.Json, Value.items.go(cells(values), acc), [])
    == List.reverse.go(&2, Value.Json, acc, values) : List<&2, Value.Json>}

# by induction on values
def read_turned(values, acc):
  match values:
    case Nil{}:
      {==}
    case Con{value, more}:
      read_turned(more, value <> acc)

# an array of a list has that list's items
law items_of:
  for +values: List<&2, Value.Json>
  {Json.items(Json.arr(values)) == values : List<&2, Value.Json>}

# from turned and read_turned
def items_of(values):
  Equal.trans(List<&2, Value.Json>, Json.items(Json.arr(values)),
    Json.items(Value.JArr{cells(values)}), values,
    Equal.cong(Value.Json, List<&2, Value.Json>,
      zz => Json.items(Value.JArr{zz}),
      Value.reverse(Value.arr.go(values, Value.JNil{}), Value.JNil{}),
      cells(values), turned(values, Value.JNil{})),
    read_turned(values, []))

# --- objects ---

# what the members of an object have for a name
def lookup(members: Value.Json, name: String) -> Maybe<&2, Value.Json>:  # noqa: L001 only proofs read it
  Check.member(Value.JObj{members}, name)

# past a member of another name, the search is that of the rest
law find_past:
  for +more: Value.Json
  for +name: String
  for +value: Value.Json
  {Value.find.at(more, name, False{}, value) == Value.find(more, name)
    : Value.Json}

# by the cases of more
def find_past(more, name, value):
  match more:
    case Value.JNull{}:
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
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# at a member of the name, the search is over
law find_here:
  for +more: Value.Json
  for +name: String
  for +value: Value.Json
  {Value.find.at(more, name, True{}, value) == value : Value.Json}

# by the cases of more
def find_here(more, name, value):
  match more:
    case Value.JNull{}:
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
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# a member is found by its name
law member_here:
  for +name: String
  for +value: Value.Json
  for +more: Value.Json
  {lookup(Value.JPair{name, value, more}, name) == Some{value}
    : Maybe<&2, Value.Json>}

# from Text.find_as_text, Text.text_same and find_here
def member_here(name, value, more):
  +same = Equal.trans(Bool, Value.find.eq(name, name), String.eq(name, name),
    True{}, Text.find_as_text(name, name), Text.text_same(name))
  %Equal.sym(Bool, Value.find.eq(name, name), True{}, same) :
    {Check.member.on(_, value, _u => Check.member.in(more, name)) == Some{value}
      : Maybe<&2, Value.Json>}
  {==}

# one of another name is passed by
law member_past:
  for +other: String
  for +value: Value.Json
  for +more: Value.Json
  for +name: String
  for +differ: {String.eq(other, name) == False{} : Bool}
  {lookup(Value.JPair{other, value, more}, name) == lookup(more, name)
    : Maybe<&2, Value.Json>}

# from Text.find_as_text and find_past
def member_past(other, value, more, name, differ):
  +miss = Equal.trans(Bool, Value.find.eq(other, name), String.eq(other, name),
    False{}, Text.find_as_text(other, name), differ)
  %Equal.sym(Bool, Value.find.eq(other, name), False{}, miss) :
    {Check.member.on(_, value, _u => Check.member.in(more, name))
      == lookup(more, name) : Maybe<&2, Value.Json>}
  {==}

# --- what ezjson says of a name ---

# whether ezjson has a name among some members, and what it gets for it
def told(+members: Value.Json, +name: String) -> Maybe<&2, Value.Json>:  # noqa: L001 only proofs read it
  Bool.pick(Maybe<&2, Value.Json>, Value.has.go(members, name),
    Some{Value.find(members, name)}, None{})

# at one more member, once it is known whether it has the name
law told_on:
  for same: Bool
  for +value: Value.Json
  for +more: Value.Json
  for +name: String
  for ih: {Check.member.in(more, name) == told(more, name)
    : Maybe<&2, Value.Json>}
  {Check.member.on(same, value, _u => Check.member.in(more, name))
    == Bool.pick(Maybe<&2, Value.Json>,
      Lazy.stop(Bool, same, True{}, _u => Value.has.go(more, name)),
      Some{Value.find.at(more, name, same, value)}, None{})
    : Maybe<&2, Value.Json>}

# by the cases of same, with find_here and find_past
def told_on(same, value, more, name, ih):
  match same:
    case True{}:
      Equal.cong(Value.Json, Maybe<&2, Value.Json>, xx => Some{xx}, value,
        Value.find.at(more, name, True{}, value),
        Equal.sym(Value.Json, Value.find.at(more, name, True{}, value), value,
          find_here(more, name, value)))
    case False{}:
      %Equal.sym(Value.Json, Value.find.at(more, name, False{}, value),
        Value.find(more, name), find_past(more, name, value)) :
        {Check.member.in(more, name) == Bool.pick(Maybe<&2, Value.Json>,
          Value.has.go(more, name), Some{_}, None{}) : Maybe<&2, Value.Json>}
      ih

# the walk over the members finds what ezjson does
law told_same:
  for members: Value.Json
  for +name: String
  {Check.member.in(members, name) == told(members, name)
    : Maybe<&2, Value.Json>}

# by induction on members
def told_same(members, name):
  match members:
    case Value.JPair{+key, +value, +more}:
      told_on(Value.find.eq(key, name), value, more, name,
        told_same(more, name))
    case Value.JBind{+txt, +size, +value, +more}:
      told_on(Value.span.eq(txt, size, name), value, more, name,
        told_same(more, name))
    case Value.JNull{}:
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
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}

# a member is what ezjson has for its name
law member_told:
  for value: Value.Json
  for +name: String
  {Check.member(value, name) == Bool.pick(Maybe<&2, Value.Json>,
    Json.has(value, name), Some{Json.get(value, name)}, None{})
    : Maybe<&2, Value.Json>}

# from told_same
def member_told(value, name):
  match value:
    case Value.JObj{members}:
      told_same(members, name)
    case Value.JPair{_, _, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
