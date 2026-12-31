# A record whose fields are taken out of its object, when it is read so at all,
# is read as it is by looking each field up in the object: it is read so only
# when no member left after its last field has the name of one, so that none of
# its names was in the object twice.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../check.bend as Check
import ../declared.bend as Declared
import ../quick.bend as Quick
import ../shape.bend as S
import ./bools.bend as Bools
import ./cells.bend as Cells
import ./text.bend as Text

# --- one field ---

# a member before these, unless it is the one to leave out
def without.on(
  same: Bool,
  key: String,
  val: Value.Json,
  others: Value.Json,
  kept: Value.Json
) -> Value.Json:
  Bool.pick(Value.Json, same, others, Value.JPair{key, val, kept})

# these members without the first pair of a name
def without(members: Value.Json, +name: String) -> Value.Json:  # noqa: L001 only proofs read it
  match members:
    case Value.JPair{+key, +val, +others}:
      without.on(Value.find.eq(key, name), key, val, others,
        without(others, name))
    case other:
      other

# what the fields after one of this name are read from
def left(value: Value.Json, +name: String) -> Value.Json:  # noqa: L001 only proofs read it
  match value:
    case Value.JObj{members}:
      Value.JObj{without(members, name)}
    case other:
      other

# a member is taken out, or kept before those that are left
law taken_on:
  for same: Bool
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  for +ih: {Quick.taken(others, name)
    == (Check.member.in(others, name), Value.JObj{without(others, name)})
    : Quick.Found()}
  {Quick.taken.on(same, val, others,
      _u => Quick.keep(key, val, Quick.taken(others, name)))
    == (Check.member.on(same, val, _u => Check.member.in(others, name)),
      Value.JObj{Bool.pick(Value.Json, same, others,
        Value.JPair{key, val, without(others, name)})}) : Quick.Found()}

# by the cases of same
def taken_on(same, key, val, others, name, ih):
  match same:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Quick.Found(), Quick.taken(others, name),
          (Check.member.in(others, name), Value.JObj{without(others, name)}),
          ih) :
        {Quick.keep(key, val, _)
          == (Check.member.in(others, name),
            Value.JObj{Value.JPair{key, val, without(others, name)}})
          : Quick.Found()}
      {==}

# what is taken is what `Check.member` finds, and the rest is without it
law taken_is:
  for +members: Value.Json
  for +name: String
  {Quick.taken(members, name)
    == (Check.member.in(members, name), Value.JObj{without(members, name)})
    : Quick.Found()}

# by induction on members, with taken_on
def taken_is(members, name):
  match members:
    case Value.JPair{+key, +val, +others}:
      taken_on(Value.find.eq(key, name), key, val, others, name,
        taken_is(others, name))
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
    case Value.JBind{_, _, _, _}:
      {==}

# the first member is taken out as `taken` would
law turn_on:
  for same: Bool
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  {Quick.turn.on(same, key, val, others, name)
    == (Check.member.on(same, val, _u => Check.member.in(others, name)),
      Value.JObj{Bool.pick(Value.Json, same, others,
        Value.JPair{key, val, without(others, name)})}) : Quick.Found()}

# by the cases of same, with taken_on
def turn_on(same, key, val, others, name):
  match same:
    case True{}:
      {==}
    case False{}:
      taken_on(False{}, key, val, others, name, taken_is(others, name))

# a field is found as `Check.member` finds it
law turn_is:
  for value: Value.Json
  for +name: String
  {Quick.turn(value, name) == (Check.member(value, name), left(value, name))
    : Quick.Found()}

# by the cases of value, with turn_on and taken_is
def turn_is(value, name):
  match value:
    case Value.JObj{members}:
      match members:
        case Value.JPair{+key, +val, +others}:
          turn_on(Value.find.eq(key, name), key, val, others, name)
        case Value.JNull{}:
          taken_is(Value.JNull{}, name)
        case Value.JBool{+x}:
          taken_is(Value.JBool{x}, name)
        case Value.JNum{+x}:
          taken_is(Value.JNum{x}, name)
        case Value.JStr{+x}:
          taken_is(Value.JStr{x}, name)
        case Value.JArr{+x}:
          taken_is(Value.JArr{x}, name)
        case Value.JObj{+x}:
          taken_is(Value.JObj{x}, name)
        case Value.JNil{}:
          taken_is(Value.JNil{}, name)
        case Value.JCons{+x, +y}:
          taken_is(Value.JCons{x, y}, name)
        case Value.JSpan{+x, +y}:
          taken_is(Value.JSpan{x, y}, name)
        case Value.JBind{+x, +y, +z, +w}:
          taken_is(Value.JBind{x, y, z, w}, name)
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
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# --- what is left for the fields after it ---

# past a member of a name that isn't the one looked for, the others are asked
law member_on:
  for +same: Bool
  for +val: Value.Json
  for +one: Maybe<&2, Value.Json>
  for +two: Maybe<&2, Value.Json>
  for +hh: {one == two : Maybe<&2, Value.Json>}
  {Check.member.on(same, val, _u => one) == Check.member.on(same, val, _u => two)
    : Maybe<&2, Value.Json>}

# by the cases of same
def member_on(same, val, one, two, hh):
  match same:
    case True{}:
      {==}
    case False{}:
      hh

# a key that is one name is not another
law other_key:
  for +key: String
  for +name: String
  for +next: String
  for +same: {Value.find.eq(key, name) == True{} : Bool}
  for +differ: {String.eq(name, next) == False{} : Bool}
  {String.eq(key, next) == False{} : Bool}

# by Text.text_equal
def other_key(key, name, next, same, differ):
  +spelt = {Equal.trans(Bool, String.eq(key, name), Value.find.eq(key, name),
    True{}, Equal.sym(Bool, Value.find.eq(key, name), String.eq(key, name),
      Text.find_as_text(key, name)), same)
    : {String.eq(key, name) == True{} : Bool}}
  Equal.trans(Bool, String.eq(key, next), String.eq(name, next), False{},
    Equal.cong(String, Bool, x => String.eq(x, next), key, name,
      Text.text_equal(key, name, spelt)), differ)

# taking out a member of another name leaves what there is for this one
law member_without:
  for +members: Value.Json
  for +name: String
  for +next: String
  for +differ: {String.eq(name, next) == False{} : Bool}
  {Check.member.in(without(members, name), next)
    == Check.member.in(members, next) : Maybe<&2, Value.Json>}

# a member, once it is named whether it is the one taken out
law member_without.on:
  for +same: Bool
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  for +next: String
  for +differ: {String.eq(name, next) == False{} : Bool}
  for +as_same: {Value.find.eq(key, name) == same : Bool}
  for +ih: {Check.member.in(without(others, name), next)
    == Check.member.in(others, next) : Maybe<&2, Value.Json>}
  {Check.member.in(Bool.pick(Value.Json, same, others,
      Value.JPair{key, val, without(others, name)}), next)
    == Check.member.in(Value.JPair{key, val, others}, next)
    : Maybe<&2, Value.Json>}

# by the cases of same, with Cells.member_past and member_on
def member_without.on(same, key, val, others, name, next, differ, as_same, ih):
  match same:
    case True{}:
      Equal.sym(Maybe<&2, Value.Json>,
        Check.member.in(Value.JPair{key, val, others}, next),
        Check.member.in(others, next),
        Cells.member_past(key, val, others, next,
          other_key(key, name, next, as_same, differ)))
    case False{}:
      member_on(Value.find.eq(key, next), val,
        Check.member.in(without(others, name), next),
        Check.member.in(others, next), ih)

# by induction on members
def member_without(members, name, next, differ):
  match members:
    case Value.JPair{+key, +val, +others}:
      member_without.on(Value.find.eq(key, name), key, val, others, name, next,
        differ, {==}, member_without(others, name, next, differ))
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
    case Value.JBind{_, _, _, _}:
      {==}

# and so for the second member of a name
law second_without:
  for +members: Value.Json
  for +name: String
  for +next: String
  for +differ: {String.eq(name, next) == False{} : Bool}
  {Check.second(without(members, name), next) == Check.second(members, next)
    : Maybe<&2, Value.Json>}

# past a member that stays, once it is named whether it has the other name
law second_on:
  for +same: Bool
  for +one: Value.Json
  for +two: Value.Json
  for +next: String
  for +found: {Check.member.in(one, next) == Check.member.in(two, next)
    : Maybe<&2, Value.Json>}
  for +ih: {Check.second(one, next) == Check.second(two, next)
    : Maybe<&2, Value.Json>}
  {Check.second.on(same, one, next, _u => Check.second(one, next))
    == Check.second.on(same, two, next, _u => Check.second(two, next))
    : Maybe<&2, Value.Json>}

# by the cases of same
def second_on(same, one, two, next, found, ih):
  match same:
    case True{}:
      found
    case False{}:
      ih

# a member, once it is named whether it is the one taken out
law second_without.on:
  for +same: Bool
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  for +next: String
  for +differ: {String.eq(name, next) == False{} : Bool}
  for +as_same: {Value.find.eq(key, name) == same : Bool}
  for +ih: {Check.second(without(others, name), next)
    == Check.second(others, next) : Maybe<&2, Value.Json>}
  {Check.second(Bool.pick(Value.Json, same, others,
      Value.JPair{key, val, without(others, name)}), next)
    == Check.second(Value.JPair{key, val, others}, next)
    : Maybe<&2, Value.Json>}

# by the cases of same, with second_on and member_without
def second_without.on(same, key, val, others, name, next, differ, as_same, ih):
  match same:
    case True{}:
      +miss = {Equal.trans(Bool, Value.find.eq(key, next), String.eq(key, next),
        False{}, Text.find_as_text(key, next),
        other_key(key, name, next, as_same, differ))
        : {Value.find.eq(key, next) == False{} : Bool}}
      %Equal.sym(Bool, Value.find.eq(key, next), False{}, miss) :
        {Check.second(others, next)
          == Check.second.on(_, others, next, _u => Check.second(others, next))
          : Maybe<&2, Value.Json>}
      {==}
    case False{}:
      second_on(Value.find.eq(key, next), without(others, name), others, next,
        member_without(others, name, next, differ), ih)

# by induction on members
def second_without(members, name, next, differ):
  match members:
    case Value.JPair{+key, +val, +others}:
      second_without.on(Value.find.eq(key, name), key, val, others, name, next,
        differ, {==}, second_without(others, name, next, differ))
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
    case Value.JBind{_, _, _, _}:
      {==}

# whether something was found
def is_some(got: Maybe<&2, Value.Json>) -> Bool:  # noqa: L001 only proofs read it
  match got:
    case Some{_}:
      True{}
    case None{}:
      False{}

# a name that no member has, none has twice
law silent_second:
  for +members: Value.Json
  for +name: String
  for +hh: {Check.member.in(members, name) == None{} : Maybe<&2, Value.Json>}
  {Check.second(members, name) == None{} : Maybe<&2, Value.Json>}

# past a member, once it is named whether it has the name
law silent_second.on:
  for +same: Bool
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  for +hh: {Check.member.on(same, val, _u => Check.member.in(others, name))
    == None{} : Maybe<&2, Value.Json>}
  for ih: @h: {Check.member.in(others, name) == None{} : Maybe<&2, Value.Json>}
    -> {Check.second(others, name) == None{} : Maybe<&2, Value.Json>}
  {Check.second.on(same, others, name, _u => Check.second(others, name))
    == None{} : Maybe<&2, Value.Json>}

# by the cases of same
def silent_second.on(same, val, others, name, hh, ih):
  match same:
    case True{}:
      Empty.absurd({Check.member.in(others, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(Equal.sym(Bool, True{},
          False{}, Equal.cong(Maybe<&2, Value.Json>, Bool, x => is_some(x),
            Some{val}, None{}, hh))))
    case False{}:
      ih(hh)

# by induction on members
def silent_second(members, name, hh):
  match members:
    case Value.JPair{+key, +val, +others}:
      silent_second.on(Value.find.eq(key, name), val, others, name, hh,
        h => silent_second(others, name, h))
    case Value.JBind{+txt, +size, +val, +others}:
      silent_second.on(Value.span.eq(txt, size, name), val, others, name, hh,
        h => silent_second(others, name, h))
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

# a name that isn't found without its first member was in the object once
law second_gone:
  for +members: Value.Json
  for +name: String
  for +hh: {Check.member.in(without(members, name), name) == None{}
    : Maybe<&2, Value.Json>}
  {Check.second(members, name) == None{} : Maybe<&2, Value.Json>}

# a member, once it is named whether it is the one taken out
law second_gone.on:
  for +same: Bool
  for +key: String
  for +val: Value.Json
  for +others: Value.Json
  for +name: String
  for +as_same: {Value.find.eq(key, name) == same : Bool}
  for +hh: {Check.member.in(Bool.pick(Value.Json, same, others,
    Value.JPair{key, val, without(others, name)}), name) == None{}
    : Maybe<&2, Value.Json>}
  for ih: @h: {Check.member.in(without(others, name), name) == None{}
    : Maybe<&2, Value.Json>} -> {Check.second(others, name) == None{}
    : Maybe<&2, Value.Json>}
  {Check.second.on(same, others, name, _u => Check.second(others, name))
    == None{} : Maybe<&2, Value.Json>}

# by the cases of same
def second_gone.on(same, key, val, others, name, as_same, hh, ih):
  match same:
    case True{}:
      hh
    case False{}:
      ih(Equal.trans(Maybe<&2, Value.Json>,
        Check.member.in(without(others, name), name),
        Check.member.on(Value.find.eq(key, name), val,
          _u => Check.member.in(without(others, name), name)), None{},
        Equal.sym(Maybe<&2, Value.Json>,
          Check.member.on(Value.find.eq(key, name), val,
            _u => Check.member.in(without(others, name), name)),
          Check.member.in(without(others, name), name),
          Equal.cong(Bool, Maybe<&2, Value.Json>,
            x => Check.member.on(x, val,
              _u => Check.member.in(without(others, name), name)),
            Value.find.eq(key, name), False{}, as_same)), hh))

# by induction on members, with silent_second
def second_gone(members, name, hh):
  match members:
    case Value.JPair{+key, +val, +others}:
      second_gone.on(Value.find.eq(key, name), key, val, others, name, {==}, hh,
        h => second_gone(others, name, h))
    case Value.JBind{+x, +y, +z, +w}:
      silent_second(Value.JBind{x, y, z, w}, name, hh)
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

# of a value, what is left has the same for another name
law member_left:
  for +value: Value.Json
  for +name: String
  for +next: String
  for +differ: {String.eq(name, next) == False{} : Bool}
  {Check.member(left(value, name), next) == Check.member(value, next)
    : Maybe<&2, Value.Json>}

# by the cases of value, with member_without
def member_left(value, name, next, differ):
  match value:
    case Value.JObj{+members}:
      member_without(members, name, next, differ)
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
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# and tells the same of another name
law repeated_left:
  for +value: Value.Json
  for +name: String
  for +next: String
  for +differ: {String.eq(name, next) == False{} : Bool}
  {Check.repeated(Nil{}, left(value, name), next)
    == Check.repeated(Nil{}, value, next) : List<&2, Value.Json>}

# by the cases of value, with second_without
def repeated_left(value, name, next, differ):
  match value:
    case Value.JObj{+members}:
      Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
        x => Check.twice(Nil{}, x), Check.second(without(members, name), next),
        Check.second(members, next),
        second_without(members, name, next, differ))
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
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# a name that what is left doesn't have wasn't in the value twice
law repeated_gone:
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +name: String
  for +hh: {Check.member(left(value, name), name) == None{}
    : Maybe<&2, Value.Json>}
  {Check.repeated(way, value, name) == Nil{} : List<&2, Value.Json>}

# by the cases of value, with second_gone
def repeated_gone(way, value, name, hh):
  match value:
    case Value.JObj{+members}:
      Equal.cong(Maybe<&2, Value.Json>, List<&2, Value.Json>,
        x => Check.twice(way, x), Check.second(members, name), None{},
        second_gone(members, name, hh))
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
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# --- the fields after it ---

# a record is read the same from two values that have the same for its field's
# name and read the same for the fields after it
law row_same:
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +of: S.Shape
  for +rest: S.Shape
  for +one: Value.Json
  for +two: Value.Json
  for +here: {Check.member(one, name) == Check.member(two, name)
    : Maybe<&2, Value.Json>}
  for +twice: {Check.repeated(Nil{}, one, name)
    == Check.repeated(Nil{}, two, name) : List<&2, Value.Json>}
  for +after: {Quick.read(rest, [one]) == Quick.read(rest, [two])
    : Maybe<&2, List<&2, S.Of(rest)>>}
  {Quick.read(S.Row{name, says, presence, of, rest}, [one])
    == Quick.read(S.Row{name, says, presence, of, rest}, [two])
    : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}

# by rewriting what is read of one into what is read of two
def row_same(name, says, presence, of, rest, one, two, here, twice, after):
  %here :
    {Quick.read(S.Row{name, says, presence, of, rest}, [one])
      == Quick.cons(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Quick.clean(
          Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          Check.repeated(Nil{}, two, name),
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of),
              Quick.read(of, Quick.given(S.sent(presence, of), _))),
            Quick.first(S.Of(rest), Quick.read(rest, [two])))),
        Some{Nil{}})
      : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
  %twice :
    {Quick.read(S.Row{name, says, presence, of, rest}, [one])
      == Quick.cons(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Quick.clean(
          Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, _,
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of),
              Quick.read(of, Quick.given(S.sent(presence, of), Check.member(one, name)))),
            Quick.first(S.Of(rest), Quick.read(rest, [two])))),
        Some{Nil{}})
      : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
  %after :
    {Quick.read(S.Row{name, says, presence, of, rest}, [one])
      == Quick.cons(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Quick.clean(
          Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          Check.repeated(Nil{}, one, name),
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of),
              Quick.read(of, Quick.given(S.sent(presence, of), Check.member(one, name)))),
            Quick.first(S.Of(rest), _))),
        Some{Nil{}})
      : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
  {==}

# a record that has no field of the name is read the same from what is left
law past:
  for +rest: S.Shape
  for +value: Value.Json
  for +name: String
  for +record: {Declared.is_record(rest) == True{} : Bool}
  for +proper: {Declared.proper(rest) == True{} : Bool}
  for +free: {Declared.has(name, Declared.names(rest)) == False{} : Bool}
  {Quick.read(rest, [left(value, name)]) == Quick.read(rest, [value])
    : Maybe<&2, List<&2, S.Of(rest)>>}

# by induction on rest, with row_same, member_left and repeated_left
def past(rest, value, name, record, proper, free):
  match rest:
    case S.End{}:
      match value:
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
    case S.Row{+next, +says, +presence, +of, +after}:
      +shape = {Bool.and(Declared.is_record(after),
        Bool.not(Declared.has(next, Declared.names(after)))) : Bool}
      +inner = {Bool.and(Declared.proper(of), Declared.proper(after)) : Bool}
      +first = Bools.left(shape, inner, proper)
      +second = Bools.right(shape, inner, proper)
      +differ = Bools.neither_left(String.eq(name, next),
        Declared.has(name, Declared.names(after)), free)
      row_same(next, says, presence, of, after, left(value, name), value,
        member_left(value, name, next, differ),
        repeated_left(value, name, next, differ),
        past(after, value, name,
          Bools.left(Declared.is_record(after),
            Bool.not(Declared.has(next, Declared.names(after))), first),
          Bools.right(Declared.proper(of), Declared.proper(after), second),
          Bools.neither_right(String.eq(name, next),
            Declared.has(name, Declared.names(after)), free)))
    case S.Str{}:
      Empty.absurd({Quick.read(S.Str{}, [left(value, name)])
        == Quick.read(S.Str{}, [value]) : Maybe<&2, List<&2, S.Of(S.Str{})>>},
        Bools.impossible(record))
    case S.One{+names}:
      Empty.absurd({Quick.read(S.One{names}, [left(value, name)])
        == Quick.read(S.One{names}, [value]) : Maybe<&2, List<&2, S.Of(S.One{names})>>},
        Bools.impossible(record))
    case S.Formed{+form}:
      Empty.absurd({Quick.read(S.Formed{form}, [left(value, name)])
        == Quick.read(S.Formed{form}, [value]) : Maybe<&2, List<&2, S.Of(S.Formed{form})>>},
        Bools.impossible(record))
    case S.Whole{+low, +high}:
      Empty.absurd({Quick.read(S.Whole{low, high}, [left(value, name)])
        == Quick.read(S.Whole{low, high}, [value]) : Maybe<&2, List<&2, S.Of(S.Whole{low, high})>>},
        Bools.impossible(record))
    case S.Signed{+low, +high}:
      Empty.absurd({Quick.read(S.Signed{low, high}, [left(value, name)])
        == Quick.read(S.Signed{low, high}, [value]) : Maybe<&2, List<&2, S.Of(S.Signed{low, high})>>},
        Bools.impossible(record))
    case S.Dec{}:
      Empty.absurd({Quick.read(S.Dec{}, [left(value, name)])
        == Quick.read(S.Dec{}, [value]) : Maybe<&2, List<&2, S.Of(S.Dec{})>>},
        Bools.impossible(record))
    case S.Flag{}:
      Empty.absurd({Quick.read(S.Flag{}, [left(value, name)])
        == Quick.read(S.Flag{}, [value]) : Maybe<&2, List<&2, S.Of(S.Flag{})>>},
        Bools.impossible(record))
    case S.Many{+of}:
      Empty.absurd({Quick.read(S.Many{of}, [left(value, name)])
        == Quick.read(S.Many{of}, [value]) : Maybe<&2, List<&2, S.Of(S.Many{of})>>},
        Bools.impossible(record))
    case S.Opt{+of}:
      Empty.absurd({Quick.read(S.Opt{of}, [left(value, name)])
        == Quick.read(S.Opt{of}, [value]) : Maybe<&2, List<&2, S.Of(S.Opt{of})>>},
        Bools.impossible(record))
    case S.Named{+label, +of}:
      Empty.absurd({Quick.read(S.Named{label, of}, [left(value, name)])
        == Quick.read(S.Named{label, of}, [value]) : Maybe<&2, List<&2, S.Of(S.Named{label, of})>>},
        Bools.impossible(record))
    case S.Strict{+of}:
      Empty.absurd({Quick.read(S.Strict{of}, [left(value, name)])
        == Quick.read(S.Strict{of}, [value]) : Maybe<&2, List<&2, S.Of(S.Strict{of})>>},
        Bools.impossible(record))
    case S.Dict{+of}:
      Empty.absurd({Quick.read(S.Dict{of}, [left(value, name)])
        == Quick.read(S.Dict{of}, [value]) : Maybe<&2, List<&2, S.Of(S.Dict{of})>>},
        Bools.impossible(record))
    case S.Obj{}:
      Empty.absurd({Quick.read(S.Obj{}, [left(value, name)])
        == Quick.read(S.Obj{}, [value]) : Maybe<&2, List<&2, S.Of(S.Obj{})>>},
        Bools.impossible(record))
    case S.Any{}:
      Empty.absurd({Quick.read(S.Any{}, [left(value, name)])
        == Quick.read(S.Any{}, [value]) : Maybe<&2, List<&2, S.Of(S.Any{})>>},
        Bools.impossible(record))

# --- when something is read ---

# whether something was read
def some(-A: Data, got: Maybe<&2, A>) -> Bool:  # noqa: L001 only proofs read it
  match got:
    case Some{_}:
      True{}
    case None{}:
      False{}

# values that were read: the first of them was
law some_one:
  for -A: Data
  for +one: Maybe<&2, A>
  for +more: Maybe<&2, List<&2, A>>
  for +hh: {some(List<&2, A>, Quick.cons(A, one, more)) == True{} : Bool}
  {some(A, one) == True{} : Bool}

# by the cases of one and more
def some_one(A, one, more, hh):
  match one more:
    case Some{_} _:
      {==}
    case None{} Some{_}:
      hh
    case None{} None{}:
      hh

# and the others
law some_more:
  for -A: Data
  for +one: Maybe<&2, A>
  for +more: Maybe<&2, List<&2, A>>
  for +hh: {some(List<&2, A>, Quick.cons(A, one, more)) == True{} : Bool}
  {some(List<&2, A>, more) == True{} : Bool}

# by the cases of one and more
def some_more(A, one, more, hh):
  match one more:
    case _ Some{_}:
      {==}
    case Some{_} None{}:
      hh
    case None{} None{}:
      hh

# and so of two read together
law some_both.one:
  for -A: Data
  for -B: Data
  for +one: Maybe<&2, A>
  for +two: Maybe<&2, B>
  for +hh: {some(Sigma<&2, &2, A, _ => B>, Quick.both(A, B, one, two)) == True{}
    : Bool}
  {some(A, one) == True{} : Bool}

# by the cases of one and two
def some_both.one(A, B, one, two, hh):
  match one two:
    case Some{_} _:
      {==}
    case None{} Some{_}:
      hh
    case None{} None{}:
      hh

# the second of them
law some_both.two:
  for -A: Data
  for -B: Data
  for +one: Maybe<&2, A>
  for +two: Maybe<&2, B>
  for +hh: {some(Sigma<&2, &2, A, _ => B>, Quick.both(A, B, one, two)) == True{}
    : Bool}
  {some(B, two) == True{} : Bool}

# by the cases of one and two
def some_both.two(A, B, one, two, hh):
  match one two:
    case _ Some{_}:
      {==}
    case Some{_} None{}:
      hh
    case None{} None{}:
      hh

# the list that the first was read of, was read
law some_first:
  for -A: Data
  for +got: Maybe<&2, List<&2, A>>
  for +hh: {some(A, Quick.first(A, got)) == True{} : Bool}
  {some(List<&2, A>, got) == True{} : Bool}

# by the cases of got
def some_first(A, got, hh):
  match got:
    case Some{_}:
      {==}
    case None{}:
      hh

# and one that there may be a value of was
law some_perhaps:
  for -A: Data
  for +got: Maybe<&2, List<&2, A>>
  for +hh: {some(Maybe<&2, A>, Quick.perhaps(A, got)) == True{} : Bool}
  {some(List<&2, A>, got) == True{} : Bool}

# by the cases of got
def some_perhaps(A, got, hh):
  match got:
    case Some{_}:
      {==}
    case None{}:
      hh

# and a field's
law some_held:
  for +presence: S.Presence
  for -A: Data
  for +got: Maybe<&2, List<&2, A>>
  for +hh: {some(S.Held(presence, A), Quick.held(presence, A, got)) == True{}
    : Bool}
  {some(List<&2, A>, got) == True{} : Bool}

# by the cases of presence
def some_held(presence, A, got, hh):
  match presence:
    case S.Optional{}:
      some_perhaps(A, got, hh)
    case S.Needed{}:
      some_first(A, got, hh)
    case S.Or{_}:
      some_first(A, got, hh)
    case S.Omittable{}:
      some_perhaps(A, got, hh)

# what was taken only when something holds, holds
law some_when:
  for -A: Data
  for +holds: Bool
  for +got: Maybe<&2, A>
  for +hh: {some(A, Quick.when(A, holds, got)) == True{} : Bool}
  {holds == True{} : Bool}

# by the cases of holds
def some_when(A, holds, got, hh):
  match holds:
    case True{}:
      {==}
    case False{}:
      hh

# --- the end of a record ---

# a name of the record's is not a key that isn't one
law apart_key:
  for +same: Bool
  for +key: String
  for +name: String
  for +names: List<&2, String>
  for +as_same: {String.eq(key, name) == same : Bool}
  for +declared: {Declared.has(name, names) == True{} : Bool}
  for +unseen: {Declared.has(key, names) == False{} : Bool}
  {same == False{} : Bool}

# by the cases of same, with Text.text_equal
def apart_key(same, key, name, names, as_same, declared, unseen):
  match same:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Declared.has(name, names), False{},
        Equal.sym(Bool, Declared.has(name, names), True{}, declared),
        Equal.trans(Bool, Declared.has(name, names), Declared.has(key, names),
          False{}, Equal.cong(String, Bool, x => Declared.has(x, names), name,
            key, Equal.sym(String, key, name,
              Text.text_equal(key, name, as_same))), unseen))

# members that have none of these names have no member of one of them
law untouched_free:
  for +members: Value.Json
  for +names: List<&2, String>
  for +name: String
  for +declared: {Declared.has(name, names) == True{} : Bool}
  for +hh: {Quick.untouched(members, names) == True{} : Bool}
  {Check.member.in(members, name) == None{} : Maybe<&2, Value.Json>}

# by induction on members, with apart_key
def untouched_free(members, names, name, declared, hh):
  match members:
    case Value.JPair{+key, +val, +more}:
      +here = {Bool.not(Declared.has(key, names)) : Bool}
      +apart = apart_key(String.eq(key, name), key, name, names, {==}, declared,
        Bools.not_true(Declared.has(key, names),
          Bools.left(here, Quick.untouched(more, names), hh)))
      Equal.trans(Maybe<&2, Value.Json>,
        Check.member.in(Value.JPair{key, val, more}, name),
        Check.member.in(more, name), None{},
        Cells.member_past(key, val, more, name, apart),
        untouched_free(more, names, name, declared,
          Bools.right(here, Quick.untouched(more, names), hh)))
    case Value.JNil{}:
      {==}
    case Value.JNull{}:
      Empty.absurd({Check.member.in(Value.JNull{}, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JBool{+x}:
      Empty.absurd({Check.member.in(Value.JBool{x}, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JNum{+x}:
      Empty.absurd({Check.member.in(Value.JNum{x}, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JStr{+x}:
      Empty.absurd({Check.member.in(Value.JStr{x}, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JArr{+x}:
      Empty.absurd({Check.member.in(Value.JArr{x}, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JObj{+x}:
      Empty.absurd({Check.member.in(Value.JObj{x}, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JCons{+x, +y}:
      Empty.absurd({Check.member.in(Value.JCons{x, y}, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JSpan{+x, +y}:
      Empty.absurd({Check.member.in(Value.JSpan{x, y}, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JBind{+x, +y, +z, +w}:
      Empty.absurd({Check.member.in(Value.JBind{x, y, z, w}, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))

# what a record may end on has no member of any of its names
law spent_free:
  for +value: Value.Json
  for +record: S.Shape
  for +name: String
  for +declared: {Declared.has(name, Declared.names(record)) == True{} : Bool}
  for +hh: {Quick.spent(value, record) == True{} : Bool}
  {Check.member(value, name) == None{} : Maybe<&2, Value.Json>}

# by the cases of value, with untouched_free
def spent_free(value, record, name, declared, hh):
  match value:
    case Value.JObj{members}:
      match members:
        case Value.JNil{}:
          {==}
        case Value.JNull{}:
          untouched_free(Value.JNull{}, Declared.names(record), name, declared, hh)
        case Value.JBool{+x}:
          untouched_free(Value.JBool{x}, Declared.names(record), name, declared, hh)
        case Value.JNum{+x}:
          untouched_free(Value.JNum{x}, Declared.names(record), name, declared, hh)
        case Value.JStr{+x}:
          untouched_free(Value.JStr{x}, Declared.names(record), name, declared, hh)
        case Value.JArr{+x}:
          untouched_free(Value.JArr{x}, Declared.names(record), name, declared, hh)
        case Value.JObj{+x}:
          untouched_free(Value.JObj{x}, Declared.names(record), name, declared, hh)
        case Value.JCons{+x, +y}:
          untouched_free(Value.JCons{x, y}, Declared.names(record), name, declared, hh)
        case Value.JSpan{+x, +y}:
          untouched_free(Value.JSpan{x, y}, Declared.names(record), name, declared, hh)
        case Value.JBind{+x, +y, +z, +w}:
          untouched_free(Value.JBind{x, y, z, w}, Declared.names(record), name, declared, hh)
        case Value.JPair{+x, +y, +z}:
          untouched_free(Value.JPair{x, y, z}, Declared.names(record), name, declared, hh)
    case Value.JNull{}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JBool{_}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JNum{_}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JStr{_}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JArr{_}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JNil{}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JCons{_, _}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JPair{_, _, _}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JSpan{_, _}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))
    case Value.JBind{_, _, _, _}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(hh))

# and is an object
law spent_object:
  for +value: Value.Json
  for +record: S.Shape
  for +hh: {Quick.spent(value, record) == True{} : Bool}
  {Json.is_obj(value) == True{} : Bool}

# by the cases of value
def spent_object(value, record, hh):
  match value:
    case Value.JObj{_}:
      {==}
    case Value.JNull{}:
      hh
    case Value.JBool{_}:
      hh
    case Value.JNum{_}:
      hh
    case Value.JStr{_}:
      hh
    case Value.JArr{_}:
      hh
    case Value.JNil{}:
      hh
    case Value.JCons{_, _}:
      hh
    case Value.JPair{_, _, _}:
      hh
    case Value.JSpan{_, _}:
      hh
    case Value.JBind{_, _, _, _}:
      hh

# --- a record ---

# what a field is taken out to be read from
def picked(  # noqa: L001 only proofs read it
  +presence: S.Presence,
  +of: S.Shape,
  +rest: S.Shape,
  +record: S.Shape,
  found: Quick.Found()
) -> Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>:
  Quick.apart(
    Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>,
    found,
    got => kept => Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
      Quick.held(presence, S.Of(of),
        Quick.read.turns(of, Quick.given(S.sent(presence, of), got), of)),
      Quick.first(S.Of(rest), Quick.read.turns(rest, [kept], record))))

# when a record is read, so is what its first field is taken out to be
law row_read:
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +of: S.Shape
  for +rest: S.Shape
  for +record: S.Shape
  for +value: Value.Json
  for +more: List<&2, Value.Json>
  for +hh: {some(List<&2, S.Of(S.Row{name, says, presence, of, rest})>,
    Quick.read.turns(S.Row{name, says, presence, of, rest}, value <> more,
      record)) == True{} : Bool}
  {some(List<&2, S.Of(S.Row{name, says, presence, of, rest})>,
    Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
      picked(presence, of, rest, record,
        (Check.member(value, name), left(value, name))),
      Quick.read.turns(S.Row{name, says, presence, of, rest}, more, record)))
    == True{} : Bool}

# by turn_is
def row_read(name, says, presence, of, rest, record, value, more, hh):
  %turn_is(value, name) :
    {some(List<&2, S.Of(S.Row{name, says, presence, of, rest})>,
      Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        picked(presence, of, rest, record, _),
        Quick.read.turns(S.Row{name, says, presence, of, rest}, more, record)))
      == True{} : Bool}
  hh

# a record that is read by taking its fields out was read from an object that
# has no member of a name of the record's that is none of those fields
law gone:
  for +rest: S.Shape
  for +value: Value.Json
  for +record: S.Shape
  for +name: String
  for +is_record: {Declared.is_record(rest) == True{} : Bool}
  for +proper: {Declared.proper(rest) == True{} : Bool}
  for +declared: {Declared.has(name, Declared.names(record)) == True{} : Bool}
  for +free: {Declared.has(name, Declared.names(rest)) == False{} : Bool}
  for +hh: {some(List<&2, S.Of(rest)>,
    Quick.read.turns(rest, [value], record)) == True{} : Bool}
  {Check.member(value, name) == None{} : Maybe<&2, Value.Json>}

# by induction on rest, with spent_free, row_read and member_left
def gone(rest, value, record, name, is_record, proper, declared, free, hh):
  match rest:
    case S.End{}:
      spent_free(value, record, name, declared,
        some_when(Unit, Quick.spent(value, record), Some{Unit{}},
          some_one(Unit,
            Quick.when(Unit, Quick.spent(value, record), Some{Unit{}}),
            Some{Nil{}}, hh)))
    case S.Row{+next, +says, +presence, +of, +after}:
      +own = {Bool.and(Declared.is_record(after),
        Bool.not(Declared.has(next, Declared.names(after)))) : Bool}
      +inner = {Bool.and(Declared.proper(of), Declared.proper(after)) : Bool}
      +kept = {left(value, next) : Value.Json}
      +one = {Quick.held(presence, S.Of(of), Quick.read.turns(of,
        Quick.given(S.sent(presence, of), Check.member(value, next)), of))
        : Maybe<&2, S.Held(presence, S.Of(of))>}
      +two = {Quick.first(S.Of(after), Quick.read.turns(after, [kept], record))
        : Maybe<&2, S.Of(after)>}
      +below = some_first(S.Of(after), Quick.read.turns(after, [kept], record),
        some_both.two(S.Held(presence, S.Of(of)), S.Of(after), one, two,
          some_one(
            Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(after)>,
            picked(presence, of, after, record,
              (Check.member(value, next), kept)), Some{Nil{}},
            row_read(next, says, presence, of, after, record, value, Nil{},
              hh))))
      +differ = {Equal.trans(Bool, String.eq(next, name), String.eq(name, next),
        False{}, Text.same_back(next, name),
        Bools.neither_left(String.eq(name, next),
          Declared.has(name, Declared.names(after)), free))
        : {String.eq(next, name) == False{} : Bool}}
      Equal.trans(Maybe<&2, Value.Json>, Check.member(value, name),
        Check.member(kept, name), None{},
        Equal.sym(Maybe<&2, Value.Json>, Check.member(kept, name),
          Check.member(value, name), member_left(value, next, name, differ)),
        gone(after, kept, record, name,
          Bools.left(Declared.is_record(after),
            Bool.not(Declared.has(next, Declared.names(after))),
            Bools.left(own, inner, proper)),
          Bools.right(Declared.proper(of), Declared.proper(after),
            Bools.right(own, inner, proper)), declared,
          Bools.neither_right(String.eq(name, next),
            Declared.has(name, Declared.names(after)), free), below))
    case S.Str{}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.One{names}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Formed{form}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Whole{low, high}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Signed{low, high}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Dec{}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Flag{}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Many{of}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Opt{of}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Named{label, of}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Strict{of}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Dict{of}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Obj{}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))
    case S.Any{}:
      Empty.absurd({Check.member(value, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(is_record))

# whether a record has all of these names
def inside(names: List<&2, String>, +record: List<&2, String>) -> Bool:  # noqa: L001 only proofs read it
  match names:
    case Nil{}:
      True{}
    case Con{name, more}:
      Bool.and(Declared.has(name, record), inside(more, record))

# names that are in a record are in one with a name more
law inside_more:
  for +names: List<&2, String>
  for +name: String
  for +record: List<&2, String>
  for +hh: {inside(names, record) == True{} : Bool}
  {inside(names, name <> record) == True{} : Bool}

# by induction on names
def inside_more(names, name, record, hh):
  match names:
    case Nil{}:
      {==}
    case Con{+next, +more}:
      Bools.both(Declared.has(next, name <> record),
        inside(more, name <> record),
        Bools.or_right(String.eq(next, name), Declared.has(next, record),
          Bools.left(Declared.has(next, record), inside(more, record), hh)),
        inside_more(more, name, record,
          Bools.right(Declared.has(next, record), inside(more, record), hh)))

# a record has its own names
law inside_self:
  for +names: List<&2, String>
  {inside(names, names) == True{} : Bool}

# by induction on names, with inside_more
def inside_self(names):
  match names:
    case Nil{}:
      {==}
    case Con{+name, +more}:
      Bools.both(Declared.has(name, name <> more), inside(more, name <> more),
        Bools.or_left(String.eq(name, name), Declared.has(name, more),
          Text.text_same(name)),
        inside_more(more, name, more, inside_self(more)))

# a record that is read by taking its fields out is read the same by looking
# them up
law turns_same:
  for +shape: S.Shape
  for +values: List<&2, Value.Json>
  for +record: S.Shape
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +within: {inside(Declared.names(shape), Declared.names(record)) == True{}
    : Bool}
  for +hh: {some(List<&2, S.Of(shape)>,
    Quick.read.turns(shape, values, record)) == True{} : Bool}
  {Quick.read.turns(shape, values, record) == Quick.read(shape, values)
    : Maybe<&2, List<&2, S.Of(shape)>>}

# by induction on shape and values, with gone, repeated_gone and past
def turns_same(shape, values, record, proper, within, hh):
  match shape values:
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
    case S.Dict{_} Nil{}:
      {==}
    case S.Dict{+of} Con{+value, +more}:
      {==}
    case S.Strict{_} Nil{}:
      {==}
    case S.End{} Nil{}:
      {==}
    case S.Row{_, _, _, _, _} Nil{}:
      {==}
    case S.Str{} Con{_, _}:
      {==}
    case S.One{_} Con{_, _}:
      {==}
    case S.Formed{_} Con{_, _}:
      {==}
    case S.Whole{_, _} Con{_, _}:
      {==}
    case S.Signed{_, _} Con{_, _}:
      {==}
    case S.Dec{} Con{_, _}:
      {==}
    case S.Flag{} Con{_, _}:
      {==}
    case S.Obj{} Con{_, _}:
      {==}
    case S.Any{} Con{_, _}:
      {==}
    case S.Many{+of} Con{value, +more}:
      match value:
        case Value.JArr{+cells}:
          +items = {Json.items(Value.JArr{cells}) : List<&2, Value.Json>}
          +one = {Quick.read.turns(of, items, of) : Maybe<&2, List<&2, S.Of(of)>>}
          +others = {Quick.read.turns(S.Many{of}, more, record)
            : Maybe<&2, List<&2, List<&2, S.Of(of)>>>}
          %turns_same(of, items, of, proper, inside_self(Declared.names(of)),
              some_one(List<&2, S.Of(of)>, one, others, hh)) :
            {Quick.cons(List<&2, S.Of(of)>, one, others)
              == Quick.cons(List<&2, S.Of(of)>, _, Quick.read(S.Many{of}, more))
              : Maybe<&2, List<&2, S.Of(S.Many{of})>>}
          %turns_same(S.Many{of}, more, record, proper, {==},
              some_more(List<&2, S.Of(of)>, one, others, hh)) :
            {Quick.cons(List<&2, S.Of(of)>, one, others)
              == Quick.cons(List<&2, S.Of(of)>, one, _)
              : Maybe<&2, List<&2, S.Of(S.Many{of})>>}
          {==}
        case Value.JNull{}:
          Empty.absurd({None{} == Quick.cons(List<&2, S.Of(of)>, None{},
              Quick.read(S.Many{of}, more))
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JBool{_}:
          Empty.absurd({None{} == Quick.cons(List<&2, S.Of(of)>, None{},
              Quick.read(S.Many{of}, more))
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JNum{_}:
          Empty.absurd({None{} == Quick.cons(List<&2, S.Of(of)>, None{},
              Quick.read(S.Many{of}, more))
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JStr{_}:
          Empty.absurd({None{} == Quick.cons(List<&2, S.Of(of)>, None{},
              Quick.read(S.Many{of}, more))
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JObj{_}:
          Empty.absurd({None{} == Quick.cons(List<&2, S.Of(of)>, None{},
              Quick.read(S.Many{of}, more))
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JNil{}:
          Empty.absurd({None{} == Quick.cons(List<&2, S.Of(of)>, None{},
              Quick.read(S.Many{of}, more))
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JCons{_, _}:
          Empty.absurd({None{} == Quick.cons(List<&2, S.Of(of)>, None{},
              Quick.read(S.Many{of}, more))
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JPair{_, _, _}:
          Empty.absurd({None{} == Quick.cons(List<&2, S.Of(of)>, None{},
              Quick.read(S.Many{of}, more))
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JSpan{_, _}:
          Empty.absurd({None{} == Quick.cons(List<&2, S.Of(of)>, None{},
              Quick.read(S.Many{of}, more))
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
        case Value.JBind{_, _, _, _}:
          Empty.absurd({None{} == Quick.cons(List<&2, S.Of(of)>, None{},
              Quick.read(S.Many{of}, more))
            : Maybe<&2, List<&2, S.Of(S.Many{of})>>}, Bools.impossible(hh))
    case S.Opt{+of} Con{+value, +more}:
      +inner = {Quick.unless.null(value) : List<&2, Value.Json>}
      +one = {Quick.perhaps(S.Of(of), Quick.read.turns(of, inner, of))
        : Maybe<&2, Maybe<&2, S.Of(of)>>}
      +others = {Quick.read.turns(S.Opt{of}, more, record)
        : Maybe<&2, List<&2, Maybe<&2, S.Of(of)>>>}
      %turns_same(of, inner, of, proper, inside_self(Declared.names(of)),
          some_perhaps(S.Of(of), Quick.read.turns(of, inner, of),
            some_one(Maybe<&2, S.Of(of)>, one, others, hh))) :
        {Quick.cons(Maybe<&2, S.Of(of)>, one, others)
          == Quick.cons(Maybe<&2, S.Of(of)>, Quick.perhaps(S.Of(of), _),
            Quick.read(S.Opt{of}, more))
          : Maybe<&2, List<&2, S.Of(S.Opt{of})>>}
      %turns_same(S.Opt{of}, more, record, proper, {==},
          some_more(Maybe<&2, S.Of(of)>, one, others, hh)) :
        {Quick.cons(Maybe<&2, S.Of(of)>, one, others)
          == Quick.cons(Maybe<&2, S.Of(of)>, one, _)
          : Maybe<&2, List<&2, S.Of(S.Opt{of})>>}
      {==}
    case S.Named{+name, +of} Con{+value, +more}:
      +one = {Quick.first(S.Of(of), Quick.read.turns(of, [value], of))
        : Maybe<&2, S.Of(of)>}
      +others = {Quick.read.turns(S.Named{name, of}, more, record)
        : Maybe<&2, List<&2, S.Of(of)>>}
      %turns_same(of, [value], of, proper, inside_self(Declared.names(of)),
          some_first(S.Of(of), Quick.read.turns(of, [value], of),
            some_one(S.Of(of), one, others, hh))) :
        {Quick.cons(S.Of(of), one, others)
          == Quick.cons(S.Of(of), Quick.first(S.Of(of), _),
            Quick.read(S.Named{name, of}, more))
          : Maybe<&2, List<&2, S.Of(S.Named{name, of})>>}
      %turns_same(S.Named{name, of}, more, record, proper, {==},
          some_more(S.Of(of), one, others, hh)) :
        {Quick.cons(S.Of(of), one, others) == Quick.cons(S.Of(of), one, _)
          : Maybe<&2, List<&2, S.Of(S.Named{name, of})>>}
      {==}
    case S.Strict{+of} Con{+value, +more}:
      {==}
    case S.End{} Con{+value, +more}:
      +one = {Quick.when(Unit, Quick.spent(value, record), Some{Unit{}})
        : Maybe<&2, Unit>}
      +others = {Quick.read.turns(S.End{}, more, record)
        : Maybe<&2, List<&2, Unit>>}
      +spent = some_when(Unit, Quick.spent(value, record), Some{Unit{}},
        some_one(Unit, one, others, hh))
      %turns_same(S.End{}, more, record, proper, {==},
          some_more(Unit, one, others, hh)) :
        {Quick.cons(Unit, one, others)
          == Quick.cons(Unit,
            Quick.when(Unit, Json.is_obj(value), Some{Unit{}}), _)
          : Maybe<&2, List<&2, Unit>>}
      %Equal.sym(Bool, Quick.spent(value, record), True{}, spent) :
        {Quick.cons(Unit, Quick.when(Unit, _, Some{Unit{}}), others)
          == Quick.cons(Unit,
            Quick.when(Unit, Json.is_obj(value), Some{Unit{}}), others)
          : Maybe<&2, List<&2, Unit>>}
      %Equal.sym(Bool, Json.is_obj(value), True{},
          spent_object(value, record, spent)) :
        {Quick.cons(Unit, Some{Unit{}}, others)
          == Quick.cons(Unit, Quick.when(Unit, _, Some{Unit{}}), others)
          : Maybe<&2, List<&2, Unit>>}
      {==}
    case S.Row{+name, +says, +presence, +of, +rest} Con{+value, +more}:
      +own = {Bool.and(Declared.is_record(rest),
        Bool.not(Declared.has(name, Declared.names(rest)))) : Bool}
      +inner = {Bool.and(Declared.proper(of), Declared.proper(rest)) : Bool}
      +first = Bools.left(own, inner, proper)
      +second = Bools.right(own, inner, proper)
      +is_record = Bools.left(Declared.is_record(rest),
        Bool.not(Declared.has(name, Declared.names(rest))), first)
      +free = Bools.not_true(Declared.has(name, Declared.names(rest)),
        Bools.right(Declared.is_record(rest),
          Bool.not(Declared.has(name, Declared.names(rest))), first))
      +below = Bools.right(Declared.proper(of), Declared.proper(rest), second)
      +declared = Bools.left(Declared.has(name, Declared.names(record)),
        inside(Declared.names(rest), Declared.names(record)), within)
      +later = Bools.right(Declared.has(name, Declared.names(record)),
        inside(Declared.names(rest), Declared.names(record)), within)
      +got = {Check.member(value, name) : Maybe<&2, Value.Json>}
      +kept = {left(value, name) : Value.Json}
      +given = {Quick.given(S.sent(presence, of), got) : List<&2, Value.Json>}
      +held = {Quick.held(presence, S.Of(of), Quick.read.turns(of, given, of))
        : Maybe<&2, S.Held(presence, S.Of(of))>}
      +after = {Quick.first(S.Of(rest), Quick.read.turns(rest, [kept], record))
        : Maybe<&2, S.Of(rest)>}
      +both = {Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), held, after)
        : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      +others = {Quick.read.turns(S.Row{name, says, presence, of, rest}, more,
        record) : Maybe<&2, List<&2,
          Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>>}
      +all = row_read(name, says, presence, of, rest, record, value, more, hh)
      +here = some_one(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, both,
        others, all)
      +of_read = some_held(presence, S.Of(of), Quick.read.turns(of, given, of),
        some_both.one(S.Held(presence, S.Of(of)), S.Of(rest), held, after,
          here))
      +rest_read = some_first(S.Of(rest),
        Quick.read.turns(rest, [kept], record),
        some_both.two(S.Held(presence, S.Of(of)), S.Of(rest), held, after,
          here))
      +once = repeated_gone(Nil{}, value, name,
        gone(rest, kept, record, name, is_record, below, declared, free,
          rest_read))
      %Equal.sym(Quick.Found(), Quick.turn(value, name), (got, kept),
          turn_is(value, name)) :
        {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          picked(presence, of, rest, record, _), others)
          == Quick.read(S.Row{name, says, presence, of, rest}, value <> more)
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      %Equal.sym(List<&2, Value.Json>, Check.repeated(Nil{}, value, name),
          Nil{}, once) :
        {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          both, others)
          == Quick.cons(
            Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
            Quick.clean(
              Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, _,
              Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
                Quick.held(presence, S.Of(of), Quick.read(of, given)),
                Quick.first(S.Of(rest), Quick.read(rest, [value])))),
            Quick.read(S.Row{name, says, presence, of, rest}, more))
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      %turns_same(of, given, of,
          Bools.left(Declared.proper(of), Declared.proper(rest), second),
          inside_self(Declared.names(of)), of_read) :
        {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          both, others)
          == Quick.cons(
            Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
            Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
              Quick.held(presence, S.Of(of), _),
              Quick.first(S.Of(rest), Quick.read(rest, [value]))),
            Quick.read(S.Row{name, says, presence, of, rest}, more))
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      %past(rest, value, name, is_record, below, free) :
        {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          both, others)
          == Quick.cons(
            Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
            Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), held,
              Quick.first(S.Of(rest), _)),
            Quick.read(S.Row{name, says, presence, of, rest}, more))
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      %turns_same(rest, [kept], record, below, later, rest_read) :
        {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          both, others)
          == Quick.cons(
            Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
            Quick.both(S.Held(presence, S.Of(of)), S.Of(rest), held,
              Quick.first(S.Of(rest), _)),
            Quick.read(S.Row{name, says, presence, of, rest}, more))
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      %turns_same(S.Row{name, says, presence, of, rest}, more, record, proper,
          within, some_more(
            Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, both,
            others, all)) :
        {Quick.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          both, others)
          == Quick.cons(
            Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, both, _)
          : Maybe<&2, List<&2, S.Of(S.Row{name, says, presence, of, rest})>>}
      {==}

# what was read by taking fields out, when it was read at all, is what looking
# them up reads
def Agrees(  # noqa: L001 only proofs read it
  -A: Data,
  turned: Maybe<&2, A>,
  read: Maybe<&2, A>
) -> Type:
  match turned:
    case Some{value}:
      {read == Some{value} : Maybe<&2, A>}
    case None{}:
      Unit

# which holds of two that are the same when something was read
law agrees:
  for -A: Data
  for +turned: Maybe<&2, A>
  for +read: Maybe<&2, A>
  for same: @h: {some(A, turned) == True{} : Bool} -> {turned == read
    : Maybe<&2, A>}
  Agrees(A, turned, read)

# by the cases of turned
def agrees(A, turned, read, same):
  match turned:
    case Some{+value}:
      Equal.sym(Maybe<&2, A>, Some{value}, read, same({==}))
    case None{}:
      Unit{}

# and so whichever way it is read
law read_by_agrees:
  for by: Bool
  for +shape: S.Shape
  for +values: List<&2, Value.Json>
  for +hh: {Declared.proper(shape) == by : Bool}
  Agrees(List<&2, S.Of(shape)>, Quick.read.by(by, shape, values),
    Quick.read(shape, values))

# by the cases of by, with turns_same
def read_by_agrees(by, shape, values, hh):
  match by:
    case True{}:
      agrees(List<&2, S.Of(shape)>, Quick.read.turns(shape, values, shape),
        Quick.read(shape, values), h => turns_same(shape, values, shape, hh,
          inside_self(Declared.names(shape)), h))
    case False{}:
      agrees(List<&2, S.Of(shape)>, Quick.read(shape, values),
        Quick.read(shape, values), _h => {==})
