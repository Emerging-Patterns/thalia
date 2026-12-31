# A strict record reads an object with no member of no field as the record
# does, and no other object at all.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ../shape.bend as S
import ../check.bend as Check
import ../declared.bend as Declared
import ./bools.bend as Bools
import ./rows.bend as Rows
import ./text.bend as Text

# whether nothing is told
def bare(errors: List<&2, Value.Json>) -> Bool:  # noqa: L001 only proofs read it
  match errors:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# whether what was read is right
def right(-A: Data, got: Check.Read<A>) -> Bool:  # noqa: L001 only proofs read it
  match got:
    case Check.Good{_}:
      True{}
    case Check.Wrong{_}:
      False{}

# with no other member, what was read stays
law known_same:
  for -A: Data
  for +got: Check.Read<A>
  for +names: List<&2, String>
  for +at: Check.At
  for +hh: {Check.known(Check.value.of(at), names) == True{} : Bool}
  {Check.strict(A, got, names, at) == got : Check.Read<A>}

# by rewriting what is known
def known_same(A, got, names, at, hh):
  match at:
    case Check.At{way, value}:
      %Equal.sym(Bool, Check.known(value, names), True{}, hh) :
        {Check.strict.on(A, _, got, value, names, way) == got : Check.Read<A>}
      {==}

# whether nothing is told of a member means it was a field's
law stray_none:
  for +named: Bool
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +more: List<&2, Value.Json>
  for +hh: {Check.stray.on(named, way, value, more) == Nil{}
    : List<&2, Value.Json>}
  {named == True{} : Bool} & {more == Nil{} : List<&2, Value.Json>}

# by the cases of named
def stray_none(named, way, value, more, hh):
  match named:
    case True{}:
      ({==}, hh)
    case False{}:
      Empty.absurd({False{} == True{} : Bool}
        & {more == Nil{} : List<&2, Value.Json>},
        Bools.impossible(Equal.cong(List<&2, Value.Json>, Bool,
          xx => bare(xx), Check.stray.on(False{}, way, value, more),
          Nil{}, hh)))

# members that nothing is told of are all fields'
law strays_none:
  for +members: Value.Json
  for +names: List<&2, String>
  for +way: List<&2, Value.Json>
  for +hh: {Check.strays.in(members, names, way) == Nil{}
    : List<&2, Value.Json>}
  {Check.known.in(members, names) == True{} : Bool}

# two that are so are so together
def both(
  one: Bool,
  two: Bool,
  first: {one == True{} : Bool},
  second: {two == True{} : Bool}
) -> {Bool.and(one, two) == True{} : Bool}:
  %Equal.sym(Bool, one, True{}, first) : {Bool.and(_, two) == True{} : Bool}
  second

# a field's member and fields' members after it are all fields'
def taken(  # noqa: L001 only proofs read it
  -named: Type,
  -rest: Type,
  -goal: Type,
  hold: named & rest,
  then: named -> rest -> goal
) -> goal:
  (one, two) = hold
  then(one)(two)

# by induction on members, with stray_none
def strays_none(members, names, way, hh):
  match members:
    case Value.JPair{+key, +value, +more}:
      taken({Declared.has(key, names) == True{} : Bool},
        {Check.strays.in(more, names, way) == Nil{} : List<&2, Value.Json>},
        {Check.known.in(Value.JPair{key, value, more}, names) == True{} : Bool},
        stray_none(Declared.has(key, names), Value.JStr{key} <> way, value,
          Check.strays.in(more, names, way), hh),
        named => rest => both(Declared.has(key, names), Check.known.in(more, names), named,
          strays_none(more, names, way, rest)))
    case Value.JBind{+src, +size, +value, +more}:
      +key = {Value.span.text(src, size) : String}
      taken({Declared.has(key, names) == True{} : Bool},
        {Check.strays.in(more, names, way) == Nil{} : List<&2, Value.Json>},
        {Check.known.in(Value.JBind{src, size, value, more}, names) == True{} : Bool},
        stray_none(Declared.has(key, names), Value.JStr{key} <> way, value,
          Check.strays.in(more, names, way), hh),
        named => rest => both(Declared.has(key, names), Check.known.in(more, names), named,
          strays_none(more, names, way, rest)))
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

# a value that nothing is told of has no other member
law clean_known:
  for +value: Value.Json
  for +names: List<&2, String>
  for +way: List<&2, Value.Json>
  for +hh: {Check.strays(value, names, way) == Nil{} : List<&2, Value.Json>}
  {Check.known(value, names) == True{} : Bool}

# by the cases of value, with strays_none
def clean_known(value, names, way, hh):
  match value:
    case Value.JObj{+members}:
      strays_none(members, names, way, hh)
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

# what was right beside some errors had none beside it
law also_good:
  for -A: Data
  for +got: Check.Read<A>
  for +errors: List<&2, Value.Json>
  for +x: A
  for +hh: {Check.also(A, got, errors) == Check.Good{x} : Check.Read<A>}
  {got == Check.Good{x} : Check.Read<A>}
    & {errors == Nil{} : List<&2, Value.Json>}

# by the cases of got and errors
def also_good(A, got, errors, x, hh):
  match got errors:
    case Check.Good{_} Nil{}:
      (hh, {==})
    case Check.Wrong{_} Nil{}:
      (hh, {==})
    case Check.Good{_} Con{+one, +more}:
      Empty.absurd({got == Check.Good{x} : Check.Read<A>}
        & {errors == Nil{} : List<&2, Value.Json>},
        Bools.impossible(Equal.cong(Check.Read<A>, Bool, xx => right(A, xx),
          Check.Wrong{one <> more}, Check.Good{x}, hh)))
    case Check.Wrong{+bad} Con{+one, +more}:
      Empty.absurd({got == Check.Good{x} : Check.Read<A>}
        & {errors == Nil{} : List<&2, Value.Json>},
        Bools.impossible(Equal.cong(Check.Read<A>, Bool, xx => right(A, xx),
          Check.Wrong{List.append(&2, Value.Json, bad, one <> more)},
          Check.Good{x}, hh)))

# a strict record that is read was read as the record, and had no other member
law strict_good:
  for -A: Data
  for +got: Check.Read<A>
  for +names: List<&2, String>
  for +at: Check.At
  for +x: A
  for +hh: {Check.strict(A, got, names, at) == Check.Good{x} : Check.Read<A>}
  {got == Check.Good{x} : Check.Read<A>}
    & {Check.known(Check.value.of(at), names) == True{} : Bool}

# by the cases of what is known, with also_good and clean_known
def strict_good.on(
  -A: Data,
  none: Bool,
  +got: Check.Read<A>,
  +value: Value.Json,
  +names: List<&2, String>,
  +way: List<&2, Value.Json>,
  +x: A,
  +same: {Check.known(value, names) == none : Bool},
  +hh: {Check.strict.on(A, none, got, value, names, way) == Check.Good{x} : Check.Read<A>}
) -> {got == Check.Good{x} : Check.Read<A>} & {Check.known(value, names) == True{} : Bool}:
  match none:
    case True{}:
      (hh, same)
    case False{}:
      taken({got == Check.Good{x} : Check.Read<A>},
        {Check.strays(value, names, way) == Nil{} : List<&2, Value.Json>},
        {got == Check.Good{x} : Check.Read<A>} & {Check.known(value, names) == True{} : Bool},
        also_good(A, got, Check.strays(value, names, way), x, hh),
        right => clean => (right, clean_known(value, names, way, clean)))

# by strict_good.on
def strict_good(A, got, names, at, x, hh):
  match at:
    case Check.At{+way, +value}:
      strict_good.on(A, Check.known(value, names), got, value, names, way, x, {==}, hh)

# --- what is written has no other member ---

# anything or so is so
def or_true(one: Bool) -> {Bool.or(one, True{}) == True{} : Bool}:
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# the first name is had
def has_first(+name: String, +names: List<&2, String>) -> {Declared.has(name, name <> names) == True{} : Bool}:
  %Equal.sym(Bool, String.eq(name, name), True{}, Text.text_same(name)) :
    {Bool.or(_, Declared.has(name, names)) == True{} : Bool}
  {==}

# one more name leaves a name had
law has_wider:
  for +key: String
  for +name: String
  for +names: List<&2, String>
  for +hh: {Declared.has(key, names) == True{} : Bool}
  {Declared.has(key, name <> names) == True{} : Bool}

# by the cases of the names being equal
def has_wider(key, name, names, hh):
  %Equal.sym(Bool, Declared.has(key, names), True{}, hh) :
    {Bool.or(String.eq(key, name), _) == True{} : Bool}
  or_true(String.eq(key, name))

# one more name leaves members known
law known_wider:
  for +members: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +hh: {Check.known.in(members, names) == True{} : Bool}
  {Check.known.in(members, name <> names) == True{} : Bool}

# by induction on members, with has_wider
def known_wider(members, name, names, hh):
  match members:
    case Value.JPair{+key, _, +more}:
      both(Declared.has(key, name <> names), Check.known.in(more, name <> names),
        has_wider(key, name, names, Bools.left(Declared.has(key, names),
          Check.known.in(more, names), hh)),
        known_wider(more, name, names, Bools.right(Declared.has(key, names),
          Check.known.in(more, names), hh)))
    case Value.JBind{+src, +size, _, +more}:
      +key = {Value.span.text(src, size) : String}
      both(Declared.has(key, name <> names), Check.known.in(more, name <> names),
        has_wider(key, name, names, Bools.left(Declared.has(key, names),
          Check.known.in(more, names), hh)),
        known_wider(more, name, names, Bools.right(Declared.has(key, names),
          Check.known.in(more, names), hh)))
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

# a value known by some names is known by one more
law value_wider:
  for +value: Value.Json
  for +name: String
  for +names: List<&2, String>
  for +hh: {Check.known(value, names) == True{} : Bool}
  {Check.known(value, name <> names) == True{} : Bool}

# by the cases of value, with known_wider
def value_wider(value, name, names, hh):
  match value:
    case Value.JObj{+members}:
      known_wider(members, name, names, hh)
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

# one of a field's name, or none, leaves a value known by one more name
law put_known:
  for +name: String
  for +values: List<&2, Value.Json>
  for +obj: Value.Json
  for +names: List<&2, String>
  for +hh: {Check.known(obj, names) == True{} : Bool}
  {Check.known(S.put(name, values, obj), name <> names) == True{} : Bool}

# by the cases of values and obj
def put_known(name, values, obj, names, hh):
  match values obj:
    case Con{_, _} Value.JObj{+members}:
      both(Declared.has(name, name <> names), Check.known.in(members, name <> names),
        has_first(name, names), known_wider(members, name, names, hh))
    case Nil{} obj:
      value_wider(obj, name, names, hh)
    case Con{_, _} Value.JNull{}:
      {==}
    case Con{_, _} Value.JBool{_}:
      {==}
    case Con{_, _} Value.JNum{_}:
      {==}
    case Con{_, _} Value.JStr{_}:
      {==}
    case Con{_, _} Value.JArr{_}:
      {==}
    case Con{_, _} Value.JNil{}:
      {==}
    case Con{_, _} Value.JCons{_, _}:
      {==}
    case Con{_, _} Value.JPair{_, _, _}:
      {==}
    case Con{_, _} Value.JSpan{_, _}:
      {==}
    case Con{_, _} Value.JBind{_, _, _, _}:
      {==}

# what a record writes has no member of no field
law writes_known:
  for +shape: S.Shape
  for +value: S.Of(shape)
  for +record: {Declared.is_record(shape) == True{} : Bool}
  for +proper: {Declared.proper(shape) == True{} : Bool}
  {Check.known(S.json(shape, value), Declared.names(shape)) == True{} : Bool}

# by induction on the fields, with put_known
def writes_known(shape, value, record, proper):
  match shape value:
    case S.Row{+name, +says, +presence, +of, +rest} Tuple{+one, +others}:
      put_known(name, S.write(of, S.held(presence, S.Of(of), one)),
        S.json(rest, others), Declared.names(rest),
        writes_known(rest, others,
          Rows.record(name, of, rest, proper),
          Rows.proper(name, of, rest, proper)))
    case S.End{} _:
      {==}
    case S.Str{} +value:
      Empty.absurd({Check.known(S.json(S.Str{}, value), Declared.names(S.Str{})) == True{}
        : Bool}, Bools.impossible(record))
    case S.One{+names} +value:
      Empty.absurd({Check.known(S.json(S.One{names}, value), Declared.names(S.One{names})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Formed{+form} +value:
      Empty.absurd({Check.known(S.json(S.Formed{form}, value), Declared.names(S.Formed{form})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Whole{+low, +high} +value:
      Empty.absurd({Check.known(S.json(S.Whole{low, high}, value), Declared.names(S.Whole{low, high})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Signed{+low, +high} +value:
      Empty.absurd({Check.known(S.json(S.Signed{low, high}, value), Declared.names(S.Signed{low, high})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Dec{} +value:
      Empty.absurd({Check.known(S.json(S.Dec{}, value), Declared.names(S.Dec{})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Flag{} +value:
      Empty.absurd({Check.known(S.json(S.Flag{}, value), Declared.names(S.Flag{})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Many{+of} +value:
      Empty.absurd({Check.known(S.json(S.Many{of}, value), Declared.names(S.Many{of})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Opt{+of} +value:
      Empty.absurd({Check.known(S.json(S.Opt{of}, value), Declared.names(S.Opt{of})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Named{+name, +of} +value:
      Empty.absurd({Check.known(S.json(S.Named{name, of}, value), Declared.names(S.Named{name, of})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Obj{} +value:
      Empty.absurd({Check.known(S.json(S.Obj{}, value), Declared.names(S.Obj{})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Any{} +value:
      Empty.absurd({Check.known(S.json(S.Any{}, value), Declared.names(S.Any{})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Strict{+of} +value:
      Empty.absurd({Check.known(S.json(S.Strict{of}, value), Declared.names(S.Strict{of})) == True{}
        : Bool}, Bools.impossible(record))
    case S.Dict{+of} +value:
      Empty.absurd({Check.known(S.json(S.Dict{of}, value), Declared.names(S.Dict{of})) == True{}
        : Bool}, Bools.impossible(record))
