# The walk as a walk of a parsed value: a record's members are taken in the
# fields' order, and one that is not the next is absent. What fits so is what
# the reading in turn and the plain reading give (laws/WalkedIsReading.bend).
import Base
import ezjson@1.13.0.0/main.bend as Json
import ezjson@1.13.0.0/src/value.bend as Value
import ../../src/check.bend as Check
import ../../src/declared.bend as Declared
import ../../src/quick.bend as Quick
import ../../src/shape.bend as S
import ../../src/facts/bools.bend as Bools
import ../../src/facts/text.bend as Text
import ../../src/facts/turns.bend as Turns
import ../../laws/defs/Walked.bend as Walked

# --- the next member ---

# the member, when it has the name
def head.on(same: Bool, key: String, val: Value.Json, others: Value.Json) -> Quick.Found():
  match same:
    case True{}:
      (Some{val}, Value.JObj{others})
    case False{}:
      (None{}, Value.JObj{Value.JPair{key, val, others}})

# the next member, when it has the name, and what is left
def head(members: Value.Json, +name: String) -> Quick.Found():
  match members:
    case Value.JPair{+key, val, others}:
      head.on(Value.find.eq(key, name), key, val, others)
    case +other:
      (None{}, Value.JObj{other})

# what was found
def got.of(found: Quick.Found()) -> Maybe<&2, Value.Json>:
  match found:
    case Tuple{got, _}:
      got

# what is left
def left.of(found: Quick.Found()) -> Value.Json:
  match found:
    case Tuple{_, left}:
      left

# the members of an object
def inner(value: Value.Json) -> Value.Json:
  match value:
    case Value.JObj{members}:
      members
    case other:
      other

# the first reading for a member that was found, the second for one that wasn't
def pick(-A: Data, got: Maybe<&2, Value.Json>, one: A, two: A) -> A:
  match got:
    case Some{_}:
      one
    case None{}:
      two

# --- what fits ---

# as `Quick.read`, of what the walk takes
def fit(+shape: S.Shape, values: List<&2, Value.Json>) -> Maybe<&2, List<&2, S.Of(shape)>>:
  match shape values:
    case _ Nil{}:
      Some{Nil{}}
    case S.Many{+of} Con{Value.JArr{cells}, more}:
      Quick.cons(List<&2, S.Of(of)>, fit(of, Json.items(Value.JArr{cells})), fit(S.Many{of}, more))
    case S.Many{_} Con{_, _}:
      None{}
    case S.Opt{+of} Con{value, more}:
      Quick.cons(Maybe<&2, S.Of(of)>, Quick.perhaps(S.Of(of), fit(of, Quick.unless.null(value))),
        fit(S.Opt{of}, more))
    case S.Named{+name, +of} Con{value, more}:
      Quick.cons(S.Of(of), Quick.first(S.Of(of), fit(of, [value])), fit(S.Named{name, of}, more))
    case S.Row{+name, +says, +presence, +of, +rest} Con{Value.JObj{+members}, more}:
      +got = got.of(head(members, name))
      Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
          Quick.held(presence, S.Of(of), pick(Maybe<&2, List<&2, S.Of(of)>>, got,
            fit(of, Quick.given(presence, got)),
            Quick.read.turns(of, Quick.given(presence, got), of))),
          Quick.first(S.Of(rest), fit(rest, [left.of(head(members, name))]))),
        fit(S.Row{name, says, presence, of, rest}, more))
    case S.Row{_, _, _, _, _} Con{_, _}:
      None{}
    case S.End{} Con{Value.JObj{Value.JNil{}}, more}:
      Quick.cons(Unit, Some{Unit{}}, fit(S.End{}, more))
    case S.End{} Con{_, _}:
      None{}
    case S.Obj{} Con{_, _}:
      None{}
    case S.Any{} Con{_, _}:
      None{}
    case shape values:
      Quick.read(shape, values)

# one value of what fits, when the text was one
def fitted(+shape: S.Shape, parsed: Maybe<&2, Value.Json>) -> Maybe<&2, S.Of(shape)>:
  match parsed:
    case Some{json}:
      Quick.first(S.Of(shape), fit(shape, [json]))
    case None{}:
      None{}

# whether all of these members have one of these names
def keys(members: Value.Json, +names: List<&2, String>) -> Bool:
  match members:
    case Value.JNil{}:
      True{}
    case Value.JPair{name, _, more}:
      Bool.and(Declared.has(name, names), keys(more, names))
    case _:
      False{}

# --- names ---

# equal names are one text
law eq_name:
  for +one: String
  for +two: String
  for +same: {Value.find.eq(one, two) == True{} : Bool}
  {one == two : String}

# by Text's find_as_text and text_equal
def eq_name(one, two, same):
  Text.text_equal(one, two, Equal.trans(Bool, String.eq(one, two), Value.find.eq(one, two), True{},
    Equal.sym(Bool, Value.find.eq(one, two), String.eq(one, two), Text.find_as_text(one, two)), same))

# members within some names are within more
law keys_more:
  for +members: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +hh: {keys(members, names) == True{} : Bool}
  {keys(members, name <> names) == True{} : Bool}

# by induction on members
def keys_more(members, name, names, hh):
  match members:
    case Value.JPair{+key, +val, +more}:
      +first = {Declared.has(key, names) : Bool}
      +after = {keys(more, names) : Bool}
      Bools.both(Declared.has(key, name <> names), keys(more, name <> names),
        Bools.or_right(String.eq(key, name), first, Bools.left(first, after, hh)),
        keys_more(more, name, names, Bools.right(first, after, hh)))
    case Value.JNil{}:
      {==}
    case Value.JNull{}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
    case Value.JBool{_}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
    case Value.JNum{_}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
    case Value.JStr{_}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
    case Value.JArr{_}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
    case Value.JObj{_}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
    case Value.JCons{_, _}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
    case Value.JSpan{_, _}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
    case Value.JBind{_, _, _, _}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
