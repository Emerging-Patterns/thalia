# JSON read as a declared value, or everything that is wrong with it.
#
# What is wrong is told as pydantic tells it ({type, loc, msg, input, ctx}). A
# text that holds a number or a flag is taken for one.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ./form.bend as Form
import ./shape.bend as S
import ./number.bend as N
import ./long.bend as Long
import ./declared.bend as Declared
import ./dict.bend as Dict

# what was read, or all that is wrong with it
type Read<-A: Data> is Data:
  Good{value: A}
  Wrong{errors: List<&2, Value.Json>}

# a value and the way to it, the last step first
type At is Data:
  At{way: List<&2, Value.Json>, value: Value.Json}

# --- reading two things ---

# what follows from what was read, unless it is wrong
def then(-A: Data, -B: Data, got: Read<A>, go: A -> Read<B>) -> Read<B>:
  match got:
    case Wrong{errors}:
      Wrong{errors}
    case Good{value}:
      go(value)

# two values, or what is wrong with either
def both(
  -A: Data,
  -B: Data,
  one: Read<A>,
  two: Read<B>
) -> Read<Sigma<&2, &2, A, _ => B>>:
  match one two:
    case Good{x} Good{y}:
      Good{(x, y)}
    case Wrong{xs} Good{_}:
      Wrong{xs}
    case Good{_} Wrong{ys}:
      Wrong{ys}
    case Wrong{xs} Wrong{ys}:
      Wrong{List.append(&2, Value.Json, xs, ys)}

# a value before others, or what is wrong with either
def cons(-A: Data, one: Read<A>, more: Read<List<&2, A>>) -> Read<List<&2, A>>:
  match one more:
    case Good{x} Good{xs}:
      Good{x <> xs}
    case Wrong{xs} Good{_}:
      Wrong{xs}
    case Good{_} Wrong{ys}:
      Wrong{ys}
    case Wrong{xs} Wrong{ys}:
      Wrong{List.append(&2, Value.Json, xs, ys)}

# what was read, with the errors found on the way to it
def after(-A: Data, errors: List<&2, Value.Json>, got: Read<A>) -> Read<A>:
  match errors got:
    case Nil{} got:
      got
    case errors Good{_}:
      Wrong{errors}
    case errors Wrong{more}:
      Wrong{List.append(&2, Value.Json, errors, more)}

# what was read, unless it is wrong
def unless(
  -A: Data,
  wrong: Bool,
  why: Unit -> Read<A>,
  got: Read<A>
) -> Read<A>:
  match wrong:
    case True{}:
      why(Unit{})
    case False{}:
      got

# --- what is wrong ---

# one thing that is wrong: what kind of thing, where, what it says to people,
# what was there, and more that belongs to it
def wrong(
  kind: String,
  way: List<&2, Value.Json>,
  says: String,
  input: Value.Json,
  more: List<&1, String & Value.Json>
) -> Value.Json:
  Json.obj(List.append(&1, String & Value.Json,
    [("type", Json.str(kind)),
      ("loc", Json.arr(List.reverse(&2, Value.Json, way))),
      ("msg", Json.str(says)), ("input", input)], more))

# a value that is not what it should be
def refuse(-A: Data, kind: String, says: String, at: At) -> Read<A>:
  At{way, value} = at
  Wrong{[wrong(kind, way, "Input should be " ++ says, value, Nil{})]}

# a member that is not there
def missing(way: List<&2, Value.Json>, input: Value.Json) -> Value.Json:
  wrong("missing", way, "Field required", input, Nil{})

# a text that is no JSON
def no_json(way: List<&2, Value.Json>) -> Value.Json:
  wrong("json_invalid", way, "JSON decode error", Json.obj(Nil{}), Nil{})

# a number on the wrong side of a bound
def bounded(
  -A: Data,
  kind: String,
  says: String,
  key: String,
  +bound: String,
  at: At
) -> Read<A>:
  At{way, value} = at
  Wrong{[wrong(kind, way, "Input should be " ++ says ++ " than or equal to "
    ++ bound, value, [("ctx", Json.obj([(key, Json.num(bound))]))])]}

# a number below what it may be
def low(-A: Data, bound: String, at: At) -> Read<A>:
  bounded(A, "greater_than_equal", "greater", "ge", bound, at)

# a number above what it may be
def high(-A: Data, bound: String, at: At) -> Read<A>:
  bounded(A, "less_than_equal", "less", "le", bound, at)

# --- single values ---

def value.of(at: At) -> Value.Json:
  At{_way, value} = at
  value

# whether a value is null
def is_null(value: Value.Json) -> Bool:
  match value:
    case Value.JNull{}:
      True{}
    case _:
      False{}

def text.of(txt: Maybe<&2, String>, at: At) -> Read<String>:
  match txt:
    case Some{txt}:
      Good{txt}
    case None{}:
      refuse(String, "string_type", "a valid string", at)

# a text
def text(+at: At) -> Read<String>:
  text.of(Json.as_str(value.of(at)), at)

# names as people list them: 'a', 'b' or 'c'
def listed(names: List<&2, String>) -> String:
  match names:
    case Nil{}:
      ""
    case Con{name, Nil{}}:
      "'" ++ name ++ "'"
    case Con{name, Con{last, Nil{}}}:
      "'" ++ name ++ "' or '" ++ last ++ "'"
    case Con{name, more}:
      "'" ++ name ++ "', " ++ listed(more)

def none.of(+names: String, at: At) -> Read<String>:
  At{way, value} = at
  Wrong{[wrong("enum", way, "Input should be " ++ names, value,
    [("ctx", Json.obj([("expected", Json.str(names))]))])]}

def one.on(
  +names: List<&2, String>,
  txt: Maybe<&2, String>,
  at: At
) -> Read<String>:
  match txt:
    case None{}:
      none.of(listed(names), at)
    case Some{+txt}:
      unless(String, Bool.not(List.contains(~String, ~String.eq, names, txt)),
        _u => none.of(listed(names), at), Good{txt})

# a text that is one of these names
def one(names: List<&2, String>, +at: At) -> Read<String>:
  one.on(names, Json.as_str(value.of(at)), at)

# --- texts of a form ---

# the word for so many characters
def characters(count: U32) -> String:
  Bool.pick(String, U32.is_eq(count, 1), " character", " characters")

# a text with too few characters, or too many
def length(
  kind: String,
  says: String,
  key: String,
  +bound: U32,
  txt: String,
  at: At
) -> Read<String>:
  At{way, _value} = at
  Wrong{[wrong(kind, way, "String should have at " ++ says ++ " " ++ N.digits(bound) ++ characters(bound),
    Json.str(txt), [("ctx", Json.obj([(key, Json.num(N.digits(bound)))]))])]}

# a text, unless its form refuses it
def formed.text(form: Form.Form, +txt: String, +at: At) -> Read<String>:
  match form:
    case Form.Length{+low, +high}:
      unless(String, Form.short(txt, low),
        _u => length("string_too_short", "least", "min_length", low, txt, at),
        unless(String, Form.long(txt, high),
          _u => length("string_too_long", "most", "max_length", high, txt, at), Good{txt}))
    case Form.DateTime{}:
      unless(String, Bool.not(Form.date_time(txt)),
        _u => refuse(String, "datetime_parsing", "a valid datetime, in RFC 3339 form", at), Good{txt})

def formed.on(form: Form.Form, txt: Maybe<&2, String>, at: At) -> Read<String>:
  match txt:
    case None{}:
      refuse(String, "string_type", "a valid string", at)
    case Some{txt}:
      formed.text(form, txt, at)

# a text of a form
def formed(form: Form.Form, +at: At) -> Read<String>:
  formed.on(form, Json.as_str(value.of(at)), at)

# --- whole numbers ---

# a text that is no whole number is told of; any other count is taken
def count.told(count: N.Count, odd: Unit -> Read<N.Count>) -> Read<N.Count>:
  match count odd:
    case N.Odd{} odd:
      odd(Unit{})
    case count _:
      Good{count}

# how JavaScript writes a number, or when that is no whole number's digits
# either, what the number's own parts say
def count.js(count: N.Count, raw: String) -> N.Count:
  match count raw:
    case N.Odd{} raw:
      Long.read(raw)
    case count _:
      count

# a number's text, or how JavaScript writes the number: 5.0 is whole too
def count.num(count: N.Count, +raw: String) -> N.Count:
  match count:
    case N.Odd{}:
      count.js(N.count(Maybe.default(&2, String, Json.num.js(raw), "")), raw)
    case count:
      count

# a number that is not whole, where one should be
def fraction(at: At) -> Read<N.Count>:
  refuse(N.Count, "int_from_float",
    "a valid integer, got a number with a fractional part", at)

def count.on(
  num: Maybe<&2, String>,
  txt: Maybe<&2, String>,
  at: At
) -> Read<N.Count>:
  match num txt:
    case Some{+raw} _:
      count.told(count.num(N.count(raw), raw), _u => fraction(at))
    case None{} Some{txt}:
      count.told(N.count(String.trim(txt)), _u => refuse(N.Count, "int_parsing",
        "a valid integer, unable to parse string as an integer", at))
    case None{} None{}:
      refuse(N.Count, "int_type", "a valid integer", at)

# what a value is as a whole number
def count(+at: At) -> Read<N.Count>:
  +value = value.of(at)
  count.on(Json.as_num(value), Json.as_str(value), at)

# a number that is not above what it may be
def under(most: Maybe<&2, U32>, +value: U32, at: At) -> Read<U32>:
  match most:
    case None{}:
      Good{value}
    case Some{+most}:
      unless(U32, U32.is_gt(value, most), _u => high(U32, N.digits(most), at),
        Good{value})

# a number that is within its bounds
def within(
  +least: U32,
  most: Maybe<&2, U32>,
  +value: U32,
  +at: At
) -> Read<U32>:
  unless(U32, U32.is_lt(value, least), _u => low(U32, N.digits(least), at),
    under(most, value, at))

def whole.of(
  +least: U32,
  most: Maybe<&2, U32>,
  count: N.Count,
  +at: At
) -> Read<U32>:
  match count:
    case N.Is{N.Plus{value}}:
      within(least, most, value, at)
    case N.Is{N.Minus{_}}:
      low(U32, N.digits(least), at)
    case N.Far{True{}}:
      low(U32, N.digits(least), at)
    case N.Far{False{}}:
      high(U32, N.digits(Maybe.default(&2, U32, most, 4294967295)), at)
    case N.Odd{}:
      Wrong{Nil{}}

# a whole number from 0 up
def whole(+least: U32, +most: Maybe<&2, U32>, +at: At) -> Read<U32>:
  then(N.Count, U32, count(at), count => whole.of(least, most, count, at))

# a whole number that is not above what it may be
def under.int(most: Maybe<&2, N.Int>, +value: N.Int, at: At) -> Read<N.Int>:
  match most:
    case None{}:
      Good{value}
    case Some{+most}:
      unless(N.Int, N.less(most, value), _u => high(N.Int, N.show(most), at),
        Good{value})

# a whole number that is within its bounds
def within.int(
  least: Maybe<&2, N.Int>,
  most: Maybe<&2, N.Int>,
  +value: N.Int,
  +at: At
) -> Read<N.Int>:
  match least:
    case None{}:
      under.int(most, value, at)
    case Some{+least}:
      unless(N.Int, N.less(value, least), _u => low(N.Int, N.show(least), at),
        under.int(most, value, at))

def signed.of(
  least: Maybe<&2, N.Int>,
  most: Maybe<&2, N.Int>,
  count: N.Count,
  +at: At
) -> Read<N.Int>:
  match count:
    case N.Is{value}:
      within.int(least, most, value, at)
    case N.Far{True{}}:
      low(N.Int, N.show(Maybe.default(&2, N.Int, least, N.Minus{4294967295})),
        at)
    case N.Far{False{}}:
      high(N.Int, N.show(Maybe.default(&2, N.Int, most, N.Plus{4294967295})),
        at)
    case N.Odd{}:
      Wrong{Nil{}}

# a whole number, below 0 too
def signed(
  +least: Maybe<&2, N.Int>,
  +most: Maybe<&2, N.Int>,
  +at: At
) -> Read<N.Int>:
  then(N.Count, N.Int, count(at), count => signed.of(least, most, count, at))

# --- other single values ---

def decimal.on(
  num: Maybe<&2, String>,
  txt: Maybe<&2, String>,
  at: At
) -> Read<S.Decimal>:
  match num txt:
    case Some{digits} _:
      Good{S.Decimal{digits}}
    case None{} Some{_}:
      refuse(S.Decimal, "float_parsing",
        "a valid number, unable to parse string as a number", at)
    case None{} None{}:
      refuse(S.Decimal, "float_type", "a valid number", at)

def number.in(txt: Maybe<&2, String>) -> Maybe<&2, String>:
  match txt:
    case None{}:
      None{}
    case Some{txt}:
      Json.as_num(Json.num(String.trim(txt)))

# a number's own text, or one in a text
def number.at(
  num: Maybe<&2, String>,
  txt: Maybe<&2, String>
) -> Maybe<&2, String>:
  match num:
    case Some{raw}:
      Json.as_num(Json.num(raw))
    case None{}:
      number.in(txt)

# a number by its digits
def decimal(+at: At) -> Read<S.Decimal>:
  +value = value.of(at)
  +txt = Json.as_str(value)
  decimal.on(number.at(Json.as_num(value), txt), txt, at)

def flag.of(yes: Bool, no: Bool, at: At) -> Read<Bool>:
  match yes no:
    case True{} _:
      Good{True{}}
    case False{} True{}:
      Good{False{}}
    case False{} False{}:
      refuse(Bool, "bool_parsing",
        "a valid boolean, unable to interpret input", at)

def flag.text(+txt: String, at: At) -> Read<Bool>:
  flag.of(List.contains(~String, ~String.eq, ["true", "1"], txt),
    List.contains(~String, ~String.eq, ["false", "0"], txt), at)

def flag.on(
  given: Maybe<&2, Bool>,
  txt: Maybe<&2, String>,
  at: At
) -> Read<Bool>:
  match given txt:
    case Some{given} _:
      Good{given}
    case None{} Some{txt}:
      flag.text(String.to_lower(txt), at)
    case None{} None{}:
      refuse(Bool, "bool_type", "a valid boolean", at)

# true or false
def flag(+at: At) -> Read<Bool>:
  +value = value.of(at)
  flag.on(Json.as_bool(value), Json.as_str(value), at)

# an object, whatever is in it
def object(+at: At) -> Read<Value.Json>:
  +value = value.of(at)
  unless(Value.Json, Bool.not(Json.is_obj(value)),
    _u => refuse(Value.Json, "dict_type", "a valid dictionary", at),
    Good{value})

# --- lists and records ---

def errors.of(-A: Data, got: Read<A>) -> List<&2, Value.Json>:
  match got:
    case Good{_}:
      Nil{}
    case Wrong{errors}:
      errors

# no errors when it is right, else those there are
def none.if(right: Bool, why: Unit -> List<&2, Value.Json>) -> List<&2, Value.Json>:
  match right:
    case True{}:
      Nil{}
    case False{}:
      why(Unit{})

def not.list(+at: At) -> List<&2, Value.Json>:
  none.if(Json.is_arr(value.of(at)),
    _u => errors.of(Unit, refuse(Unit, "list_type", "a valid list", at)))

def no.record(at: At) -> List<&2, Value.Json>:
  errors.of(Unit, refuse(Unit, "model_attributes_type",
    "a valid dictionary or object to extract fields from", at))

def not.record(+at: At) -> List<&2, Value.Json>:
  none.if(Json.is_obj(value.of(at)), _u => no.record(at))

# the values of a list, each at its place in it
def numbered(
  values: List<&2, Value.Json>,
  +way: List<&2, Value.Json>,
  +n: U32
) -> List<&2, At>:
  match values:
    case Nil{}:
      Nil{}
    case Con{value, more}:
      At{Json.num(N.digits(n)) <> way, value}
        <> numbered(more, way, U32.add(n, 1))

# the values of a list, each with the way to it; none of what is no list
def items(at: At) -> List<&2, At>:
  At{way, value} = at
  numbered(Json.items(value), way, 0)

# a value there is one of
def first(-A: Data, got: Read<List<&2, A>>) -> Read<A>:
  match got:
    case Wrong{errors}:
      Wrong{errors}
    case Good{Con{value, _}}:
      Good{value}
    case Good{Nil{}}:
      Wrong{Nil{}}

# a value there may be one of
def perhaps(-A: Data, got: Read<List<&2, A>>) -> Read<Maybe<&2, A>>:
  match got:
    case Wrong{errors}:
      Wrong{errors}
    case Good{Con{value, _}}:
      Good{Some{value}}
    case Good{Nil{}}:
      Good{None{}}

def unless.null(+at: At) -> List<&2, At>:
  Bool.pick(List<&2, At>, is_null(value.of(at)), Nil{}, [at])

# what of a field there is to read: what was given, or what stands in for it
def given(
  presence: S.Presence,
  +way: List<&2, Value.Json>,
  got: Maybe<&2, Value.Json>
) -> List<&2, At>:
  match presence got:
    case S.Optional{} Some{value}:
      unless.null(At{way, value})
    case S.Needed{} Some{value}:
      [At{way, value}]
    case S.Or{_} Some{value}:
      [At{way, value}]
    case S.Or{value} None{}:
      [At{way, value}]
    case S.Omittable{} Some{value}:
      [At{way, value}]
    case S.Omittable{} None{}:
      Nil{}
    case S.Optional{} None{}:
      Nil{}
    case S.Needed{} None{}:
      Nil{}

# the field that has to be there and isn't
def lacking(
  presence: S.Presence,
  way: List<&2, Value.Json>,
  got: Maybe<&2, Value.Json>,
  input: Value.Json
) -> List<&2, Value.Json>:
  match presence got:
    case S.Needed{} None{}:
      [missing(way, input)]
    case _ _:
      Nil{}

# a field's value: an optional one may be none, any other is there
def held(
  presence: S.Presence,
  -A: Data,
  got: Read<List<&2, A>>
) -> Read<S.Held(presence, A)>:
  match presence:
    case S.Optional{}:
      perhaps(A, got)
    case S.Needed{}:
      first(A, got)
    case S.Or{_}:
      first(A, got)
    case S.Omittable{}:
      perhaps(A, got)

# a member's value when it has the name looked for, else what the others have
def member.on(
  same: Bool,
  value: Value.Json,
  others: Unit -> Maybe<&2, Value.Json>
) -> Maybe<&2, Value.Json>:
  match same:
    case True{}:
      Some{value}
    case False{}:
      others(Unit{})

# what some members have for a name
def member.in(members: Value.Json, +name: String) -> Maybe<&2, Value.Json>:
  match members:
    case Value.JPair{key, value, others}:
      member.on(Value.find.eq(key, name), value, _u => member.in(others, name))
    case Value.JBind{txt, size, value, others}:
      member.on(Value.span.eq(txt, size, name), value,
        _u => member.in(others, name))
    case _:
      None{}

# an object's value of a name, when it has one
def member(value: Value.Json, name: String) -> Maybe<&2, Value.Json>:
  match value:
    case Value.JObj{members}:
      member.in(members, name)
    case _:
      None{}

def way.of(at: At) -> List<&2, Value.Json>:
  At{way, _value} = at
  way

# --- a name that came twice ---

# the member of a name after the first, once it is named whether this is it
def second.on(
  same: Bool,
  others: Value.Json,
  name: String,
  other: Unit -> Maybe<&2, Value.Json>
) -> Maybe<&2, Value.Json>:
  match same:
    case True{}:
      member.in(others, name)
    case False{}:
      other(Unit{})

# the second member of a name in a chain of members
def second(members: Value.Json, +name: String) -> Maybe<&2, Value.Json>:
  match members:
    case Value.JPair{key, _, +others}:
      second.on(Value.find.eq(key, name), others, name,
        _u => second(others, name))
    case Value.JBind{txt, size, _, +others}:
      second.on(Value.span.eq(txt, size, name), others, name,
        _u => second(others, name))
    case _:
      None{}

# what is told of the second member of a name, at the way to the name
def twice(
  way: List<&2, Value.Json>,
  got: Maybe<&2, Value.Json>
) -> List<&2, Value.Json>:
  match got:
    case None{}:
      Nil{}
    case Some{value}:
      [wrong("duplicate_forbidden", way, "Duplicate inputs are not permitted",
        value, Nil{})]

# what is told when an object has a name twice: only a name that is looked for
# is told of
def repeated(
  way: List<&2, Value.Json>,
  value: Value.Json,
  name: String
) -> List<&2, Value.Json>:
  match value:
    case Value.JObj{members}:
      twice(way, second(members, name))
    case _:
      Nil{}

# a field of a record, given the values read of it; a value that is no record
# lacks none of its own, its end says so
def own(
  -A: Data,
  +presence: S.Presence,
  way: List<&2, Value.Json>,
  got: Maybe<&2, Value.Json>,
  at: At,
  one: Read<List<&2, A>>
) -> Read<S.Held(presence, A)>:
  +value = value.of(at)
  after(S.Held(presence, A),
    Bool.pick(List<&2, Value.Json>, Json.is_obj(value),
      lacking(presence, way, got, value), Nil{}), held(presence, A, one))

# `own`, after what is told of a name that the field's object has twice
def own.once(
  -A: Data,
  +presence: S.Presence,
  +way: List<&2, Value.Json>,
  name: String,
  got: Maybe<&2, Value.Json>,
  +at: At,
  one: Read<List<&2, A>>
) -> Read<S.Held(presence, A)>:
  after(S.Held(presence, A), repeated(way, value.of(at), name),
    own(A, presence, way, got, at, one))

# --- a strict record ---

# whether every member of these has one of these names
def known.in(members: Value.Json, +names: List<&2, String>) -> Bool:
  match members:
    case Value.JPair{key, _, more}:
      Bool.and(Declared.has(key, names), known.in(more, names))
    case Value.JBind{src, size, _, more}:
      Bool.and(Declared.has(Value.span.text(src, size), names), known.in(more, names))
    case _:
      True{}

# whether a value has no member but of these names; what is no object has none
def known(value: Value.Json, names: List<&2, String>) -> Bool:
  match value:
    case Value.JObj{members}:
      known.in(members, names)
    case _:
      True{}

# a member of no field, when it is one, before what is told of the others
def stray.on(
  named: Bool,
  way: List<&2, Value.Json>,
  value: Value.Json,
  more: List<&2, Value.Json>
) -> List<&2, Value.Json>:
  match named:
    case True{}:
      more
    case False{}:
      wrong("extra_forbidden", way, "Extra inputs are not permitted", value, Nil{}) <> more

# what is told of the members that no name is for, each at the way to it
def strays.in(
  members: Value.Json,
  +names: List<&2, String>,
  +way: List<&2, Value.Json>
) -> List<&2, Value.Json>:
  match members:
    case Value.JPair{+key, value, more}:
      stray.on(Declared.has(key, names), Json.str(key) <> way, value, strays.in(more, names, way))
    case Value.JBind{src, size, value, more}:
      +key = Value.span.text(src, size)
      stray.on(Declared.has(key, names), Json.str(key) <> way, value, strays.in(more, names, way))
    case _:
      Nil{}

# what is told of an object's members that no name is for
def strays(value: Value.Json, names: List<&2, String>, way: List<&2, Value.Json>) -> List<&2, Value.Json>:
  match value:
    case Value.JObj{members}:
      strays.in(members, names, way)
    case _:
      Nil{}

# what was read, with the errors found beside it told after its own
def also(-A: Data, got: Read<A>, errors: List<&2, Value.Json>) -> Read<A>:
  match got errors:
    case got Nil{}:
      got
    case Good{_} errors:
      Wrong{errors}
    case Wrong{more} errors:
      Wrong{List.append(&2, Value.Json, more, errors)}

# a strict record's value, by whether it has no other member: when it has, each
# is told of after what is told of its fields
def strict.on(
  -A: Data,
  none: Bool,
  got: Read<A>,
  value: Value.Json,
  names: List<&2, String>,
  way: List<&2, Value.Json>
) -> Read<A>:
  match none:
    case True{}:
      got
    case False{}:
      also(A, got, strays(value, names, way))

# a strict record's value, or what is wrong with it
def strict(-A: Data, got: Read<A>, names: List<&2, String>, at: At) -> Read<A>:
  At{way, +value} = at
  +names = names
  strict.on(A, known(value, names), got, value, names, way)

# --- a map ---

# the values of an object's members, each with the way to it
def entries(members: List<&2, Dict.Member()>, +way: List<&2, Value.Json>) -> List<&2, At>:
  match members:
    case Nil{}:
      Nil{}
    case Con{Tuple{name, value}, more}:
      At{Json.str(name) <> way, value} <> entries(more, way)

# what is told of each of these members, the second of its name
def doubled(members: List<&2, Dict.Member()>, +way: List<&2, Value.Json>) -> List<&2, Value.Json>:
  match members:
    case Nil{}:
      Nil{}
    case Con{Tuple{name, value}, more}:
      wrong("duplicate_forbidden", Json.str(name) <> way, "Duplicate inputs are not permitted",
        value, Nil{}) <> doubled(more, way)

def not.map(+at: At) -> List<&2, Value.Json>:
  none.if(Json.is_obj(value.of(at)),
    _u => errors.of(Unit, refuse(Unit, "dict_type", "a valid dictionary", at)))

# each value after its name
def named.values(-A: Data, names: List<&2, String>, got: Read<List<&2, A>>) -> Read<List<&2, S.Named.value(A)>>:
  match got:
    case Wrong{errors}:
      Wrong{errors}
    case Good{values}:
      Good{S.zip(A, names, values)}

# a map's value, from what was read of its members' values: a value that is no
# object has no member, and a name that comes twice is told of after what is
# wrong with the values
def map(
  -A: Data,
  +at: At,
  +members: List<&2, Dict.Member()>,
  got: Read<List<&2, A>>
) -> Read<List<&2, S.Named.value(A)>>:
  At{way, _value} = at
  also(List<&2, S.Named.value(A)>,
    after(List<&2, S.Named.value(A)>, not.map(at), named.values(A, S.keys(Value.Json, members), got)),
    doubled(Dict.twice(members), way))

# --- a value ---

# every value of a list, all of one shape (why a list: shape.bend, `write`)
def read(+shape: S.Shape, ats: List<&2, At>) -> Read<List<&2, S.Of(shape)>>:  # noqa: S010 one case a shape
  match shape ats:
    case _ Nil{}:
      Good{Nil{}}
    case S.Str{} Con{at, more}:
      cons(String, text(at), read(S.Str{}, more))
    case S.One{+names} Con{at, more}:
      cons(String, one(names, at), read(S.One{names}, more))
    case S.Formed{+form} Con{at, more}:
      cons(String, formed(form, at), read(S.Formed{form}, more))
    case S.Whole{+least, +most} Con{at, more}:
      cons(U32, whole(least, most, at), read(S.Whole{least, most}, more))
    case S.Signed{+least, +most} Con{at, more}:
      cons(N.Int, signed(least, most, at), read(S.Signed{least, most}, more))
    case S.Dec{} Con{at, more}:
      cons(S.Decimal, decimal(at), read(S.Dec{}, more))
    case S.Flag{} Con{at, more}:
      cons(Bool, flag(at), read(S.Flag{}, more))
    case S.Obj{} Con{at, more}:
      cons(Value.Json, object(at), read(S.Obj{}, more))
    case S.Any{} Con{at, more}:
      cons(Value.Json, Good{value.of(at)}, read(S.Any{}, more))
    case S.Many{+of} Con{+at, more}:
      cons(List<&2, S.Of(of)>,
        after(List<&2, S.Of(of)>, not.list(at), read(of, items(at))),
        read(S.Many{of}, more))
    case S.Opt{+of} Con{at, more}:
      cons(Maybe<&2, S.Of(of)>,
        perhaps(S.Of(of), read(of, unless.null(at))), read(S.Opt{of}, more))
    case S.Named{+name, +of} Con{at, more}:
      cons(S.Of(of), first(S.Of(of), read(of, [at])),
        read(S.Named{name, of}, more))
    case S.Strict{+of} Con{+at, more}:
      cons(S.Of(of), strict(S.Of(of), first(S.Of(of), read(of, [at])), Declared.names(of), at),
        read(S.Strict{of}, more))
    case S.Dict{+of} Con{+at, more}:
      +members = {Json.members(value.of(at)) : List<&2, Dict.Member()>}
      cons(List<&2, S.Named.value(S.Of(of))>,
        map(S.Of(of), at, members, read(of, entries(members, way.of(at)))),
        read(S.Dict{of}, more))
    case S.End{} Con{at, more}:
      cons(Unit, after(Unit, not.record(at), Good{Unit{}}), read(S.End{}, more))
    case S.Row{+name, +says, +presence, +of, +rest} Con{+at, more}:
      +way = {Json.str(name) <> way.of(at) : List<&2, Value.Json>}
      +got = member(value.of(at), name)
      cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        both(S.Held(presence, S.Of(of)), S.Of(rest),
          own.once(S.Of(of), presence, way, name, got, at,
            read(of, given(S.sent(presence, of), way, got))), first(S.Of(rest), read(rest, [at]))),
        read(S.Row{name, says, presence, of, rest}, more))

# a field: what was given for it, or what is wrong with that. `input` is what
# it was looked for in
def field(
  +presence: S.Presence,
  +shape: S.Shape,
  +way: List<&2, Value.Json>,
  +got: Maybe<&2, Value.Json>,
  input: Value.Json
) -> Read<S.Held(presence, S.Of(shape))>:
  after(S.Held(presence, S.Of(shape)), lacking(presence, way, got, input),
    held(presence, S.Of(shape), read(shape, given(S.sent(presence, shape), way, got))))
