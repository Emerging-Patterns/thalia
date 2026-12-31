# Walking a body changes nothing of what a route is given: what the walk takes
# is what reading the parsed body gives, and otherwise the body is parsed and
# read from the same octets
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/octets.bend as Octets
import ezjson@1.15.0.0/src/utf8.bend as Utf8
import ezjson@1.15.0.0/src/value.bend as Value
import ezjson@1.15.0.0/src/facts/octets.bend as JsonFacts
import ezjson@1.15.0.0/src/facts/octets/held.bend as Held
import 0xb8685a1199becb25163d4313eaae360a/src/shape.bend as S
import 0xb8685a1199becb25163d4313eaae360a/src/check.bend as Check
import 0xb8685a1199becb25163d4313eaae360a/src/quick.bend as Quick
import 0xb8685a1199becb25163d4313eaae360a/src/walk.bend as Walk
import 0xb8685a1199becb25163d4313eaae360a/src/facts.bend as Facts
import 0xb8685a1199becb25163d4313eaae360a/src/facts/bools.bend as Bools
import 0xb8685a1199becb25163d4313eaae360a/src/facts/text.bend as Text
import 0xb8685a1199becb25163d4313eaae360a/src/facts/walk.bend as Walks
import 0xb8685a1199becb25163d4313eaae360a/src/facts/defs/walked.bend as Walked
import 0xb8685a1199becb25163d4313eaae360a/src/declared.bend as Shapes
import ../../src/input.bend as I
import ../../src/unicode.bend as U
import 0xb8685a1199becb25163d4313eaae360a/src/flat.bend as Flat
import 0xb8685a1199becb25163d4313eaae360a/src/facts/flat.bend as FlatFacts
import ./Flattened.bend as Flattened
import ./Parsed.bend as Parsed
import ./Scanned.bend as Scanned

# --- names ---

# whether every input is in the body
def bodies(inputs: List<&2, I.Input>) -> Bool:
  match inputs:
    case Nil{}:
      True{}
    case Con{I.Input{I.Body{}, _}, more}:
      bodies(more)
    case _:
      False{}

# whether all of some names are among others
def among(names: List<&2, String>, +known: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      True{}
    case Con{name, more}:
      Bool.and(Shapes.has(name, known), among(more, known))

# what follows from either of two
def either(
  one: Bool,
  +two: Bool,
  -G: Type,
  +holds: {Bool.or(one, two) == True{} : Bool},
  left: @e: {one == True{} : Bool} -> G,
  right: @e: {two == True{} : Bool} -> G
) -> G:
  match one:
    case True{}:
      left({==})
    case False{}:
      right(holds)

# true and false are not the same
def not_both(-A: Type, +no: {False{} == True{} : Bool}) -> A:
  Empty.absurd(A, Bools.impossible(no))

# a name among some is one of the others, when all of them are
def has_among(
  +name: String,
  names: List<&2, String>,
  +known: List<&2, String>,
  +has: {Shapes.has(name, names) == True{} : Bool},
  +all: {among(names, known) == True{} : Bool}
) -> {Shapes.has(name, known) == True{} : Bool}:
  match names:
    case Nil{}:
      not_both({Shapes.has(name, known) == True{} : Bool}, has)
    case Con{+first, +more}:
      +held = {all : {among(first <> more, known) == True{} : Bool}}
      either(String.eq(name, first), Shapes.has(name, more), {Shapes.has(name, known) == True{} : Bool}, has,
        e => %Equal.sym(String, name, first, Text.text_equal(name, first, e)) :
            {Shapes.has(_, known) == True{} : Bool}
          Bools.left(Shapes.has(first, known), among(more, known), held),
        h => has_among(name, more, known, h, Bools.right(Shapes.has(first, known), among(more, known), held)))

def or_true(one: Bool, two: Bool, +holds: {two == True{} : Bool}) ->  # noqa: S003
  {Bool.or(one, two) == True{} : Bool}:
  match one:
    case True{}:
      {==}
    case False{}:
      holds

# a name among some is among them with one more before
def among_wider(
  names: List<&2, String>,
  +first: String,
  +known: List<&2, String>,
  +all: {among(names, known) == True{} : Bool}
) -> {among(names, first <> known) == True{} : Bool}:
  match names:
    case Nil{}:
      {==}
    case Con{+name, +more}:
      Bools.both(Shapes.has(name, first <> known), among(more, first <> known),
        or_true(String.eq(name, first), Shapes.has(name, known),
          Bools.left(Shapes.has(name, known), among(more, known), all)),
        among_wider(more, first, known, Bools.right(Shapes.has(name, known), among(more, known), all)))

def among_self(names: List<&2, String>) -> {among(names, names) == True{} : Bool}:
  match names:
    case Nil{}:
      {==}
    case Con{+name, +more}:
      Bools.both(Shapes.has(name, name <> more), among(more, name <> more),
        %Equal.sym(Bool, String.eq(name, name), True{}, Text.text_same(name)) :
          {Bool.or(_, Shapes.has(name, more)) == True{} : Bool}
        {==},
        among_wider(more, name, more, among_self(more)))

def has_step(
  +name: String,
  +taken: String,
  +first: String,
  same: Bool,
  +e: {String.eq(first, taken) == same : Bool},
  +more: List<&2, String>,
  +has: {Shapes.has(name, Walked.without(taken, first <> more)) == True{} : Bool},
  rest: @h: {Shapes.has(name, Walked.without(taken, more)) == True{} : Bool} ->{Shapes.has(name, more)  # noqa: S003
    == True{} : Bool}
) -> {Shapes.has(name, first <> more) == True{} : Bool}:
  match same:
    case True{}:
      or_true(String.eq(name, first), Shapes.has(name, more),
        %e : {Shapes.has(name, Bool.pick(List<&2, String>, _, more, first <> Walked.without(taken, more)))
          == True{} : Bool}
        has)
    case False{}:
      either(String.eq(name, first), Shapes.has(name, Walked.without(taken, more)),
        {Shapes.has(name, first <> more) == True{} : Bool},
        %e : {Shapes.has(name, Bool.pick(List<&2, String>, _, more, first <> Walked.without(taken, more)))
          == True{} : Bool}
        has,
        h => %Equal.sym(Bool, String.eq(name, first), True{}, h) : {Bool.or(_, Shapes.has(name, more)) == True{} : Bool}
          {==},
        h => or_true(String.eq(name, first), Shapes.has(name, more), rest(h)))

# what is left of some names has no name they don't
def has_left(
  names: List<&2, String>,
  +name: String,
  +taken: String,
  +has: {Shapes.has(name, Walked.without(taken, names)) == True{} : Bool}
) -> {Shapes.has(name, names) == True{} : Bool}:
  match names:
    case Nil{}:
      has
    case Con{+first, +more}:
      has_step(name, taken, first, String.eq(first, taken), {==}, more, has, h => has_left(more, name, taken, h))

# what is left of some names has no name they don't

def among_left.on(
  same: Bool,
  +taken: String,
  +first: String,
  +more: List<&2, String>,
  +known: List<&2, String>,
  +e: {String.eq(first, taken) == same : Bool},
  +all: {among(first <> more, known) == True{} : Bool},
  +rest: {among(Walked.without(taken, more), known) == True{} : Bool}
) -> {among(Walked.without(taken, first <> more), known) == True{} : Bool}:
  match same:
    case True{}:
      %Equal.sym(Bool, String.eq(first, taken), True{}, e) :
        {among(Bool.pick(List<&2, String>, _, more, first <> Walked.without(taken, more)), known) == True{} : Bool}
      Bools.right(Shapes.has(first, known), among(more, known), all)
    case False{}:
      %Equal.sym(Bool, String.eq(first, taken), False{}, e) :
        {among(Bool.pick(List<&2, String>, _, more, first <> Walked.without(taken, more)), known) == True{} : Bool}
      Bools.both(Shapes.has(first, known), among(Walked.without(taken, more), known),
        Bools.left(Shapes.has(first, known), among(more, known), all), rest)

def among_left(
  +taken: String,
  names: List<&2, String>,
  +known: List<&2, String>,
  +all: {among(names, known) == True{} : Bool}
) -> {among(Walked.without(taken, names), known) == True{} : Bool}:
  match names:
    case Nil{}:
      {==}
    case Con{+first, +more}:
      +held = {all : {among(first <> more, known) == True{} : Bool}}
      among_left.on(String.eq(first, taken), taken, first, more, known, {==}, held,
        among_left(taken, more, known, Bools.right(Shapes.has(first, known), among(more, known), held)))

def any_holds(
  same: Bool,
  +name: String,
  +more: List<&2, String>,
  +has: {List.contains(~String, ~String.eq, more, name) == True{} : Bool}
) -> {List.any.if(_u => List.contains(~String, ~String.eq, more, name), same) == True{} : Bool}:
  match same:
    case True{}:
      {==}
    case False{}:
      has

# --- a closed object ---

# a list's look-up is `has`, whichever way the names are compared
def contains_has(
  +name: String,
  known: List<&2, String>,
  +has: {Shapes.has(name, known) == True{} : Bool}
) -> {List.contains(~String, ~String.eq, known, name) == True{} : Bool}:
  match known:
    case Nil{}:
      has
    case Con{+first, +more}:
      either(String.eq(first, name), Shapes.has(name, more),
        {List.contains(~String, ~String.eq, first <> more, name) == True{} : Bool},
        %Text.same_back(name, first) : {Bool.or(_, Shapes.has(name, more)) == True{} : Bool}
        has,
        h => %Equal.sym(Bool, String.eq(first, name), True{}, h) :
            {List.any.if(_u => List.contains(~String, ~String.eq, more, name), _) == True{} : Bool}
          {==},
        h => any_holds(String.eq(first, name), name, more, contains_has(name, more, h)))

# no member of it is one that no input is for
def strays_none(
  members: Value.Json,
  +names: List<&2, String>,
  +known: List<&2, String>,
  +only: {Walked.only(members, names) == True{} : Bool},
  +all: {among(names, known) == True{} : Bool}
) -> {I.strays(members, known) == [] : List<&2, Value.Json>}:
  match members:
    case Value.JNil{}:
      {==}
    case Value.JPair{+key, value, +more}:
      +held = {only : {Walked.only(Value.JPair{key, value, more}, names) == True{} : Bool}}
      %Equal.sym(Bool, List.contains(~String, ~String.eq, known, key), True{},
          contains_has(key, known, has_among(key, names, known,
            Bools.left(Shapes.has(key, names), Walked.only(more, Walked.without(key, names)), held), all))) :
        {I.with(Value.Json, Bool.not(_), I.stray(key, value), I.strays(more, known)) == [] : List<&2, Value.Json>}
      strays_none(more, Walked.without(key, names), known,
        Bools.right(Shapes.has(key, names), Walked.only(more, Walked.without(key, names)), held),
        among_left(key, names, known, all))
    case Value.JNull{}:
      not_both({I.strays(Value.JNull{}, known) == [] : List<&2, Value.Json>}, only)
    case Value.JBool{+b}:
      not_both({I.strays(Value.JBool{b}, known) == [] : List<&2, Value.Json>}, only)
    case Value.JNum{+b}:
      not_both({I.strays(Value.JNum{b}, known) == [] : List<&2, Value.Json>}, only)
    case Value.JStr{+b}:
      not_both({I.strays(Value.JStr{b}, known) == [] : List<&2, Value.Json>}, only)
    case Value.JArr{+b}:
      not_both({I.strays(Value.JArr{b}, known) == [] : List<&2, Value.Json>}, only)
    case Value.JObj{+b}:
      not_both({I.strays(Value.JObj{b}, known) == [] : List<&2, Value.Json>}, only)
    case Value.JCons{+b, +c}:
      not_both({I.strays(Value.JCons{b, c}, known) == [] : List<&2, Value.Json>}, only)
    case Value.JSpan{+b, +c}:
      not_both({I.strays(Value.JSpan{b, c}, known) == [] : List<&2, Value.Json>}, only)
    case Value.JBind{+b, +c, +d, +f}:
      not_both({I.strays(Value.JBind{b, c, d, f}, known) == [] : List<&2, Value.Json>}, only)

def not_left(
  +name: String,
  +taken: String,
  +names: List<&2, String>,
  left: Bool,
  +e: {Shapes.has(name, Walked.without(taken, names)) == left : Bool},
  +not: {Shapes.has(name, names) == False{} : Bool}
) -> {Shapes.has(name, Walked.without(taken, names)) == False{} : Bool}:
  match left:
    case False{}:
      e
    case True{}:
      not_both({Shapes.has(name, Walked.without(taken, names)) == False{} : Bool},
        Equal.trans(Bool, False{}, Shapes.has(name, names), True{},
          Equal.sym(Bool, Shapes.has(name, names), False{}, not), has_left(names, name, taken, e)))

def member_none.on(
  +key: String,
  +value: Value.Json,
  +more: Value.Json,
  +names: List<&2, String>,
  +name: String,
  same: Bool,
  +e: {Value.find.eq(key, name) == same : Bool},
  +has: {Shapes.has(key, names) == True{} : Bool},
  +not: {Shapes.has(name, names) == False{} : Bool},
  +rest: {Check.member.in(more, name) == None{} : Maybe<&2, Value.Json>}
) -> {Check.member.on(same, value, _u => Check.member.in(more, name)) == None{} : Maybe<&2,
  Value.Json>}:
  match same:
    case False{}:
      rest
    case True{}:
      not_both({Some{value} == None{} : Maybe<&2, Value.Json>},
        Equal.trans(Bool, False{}, Shapes.has(name, names), True{},
          Equal.sym(Bool, Shapes.has(name, names), False{}, not),
          %Text.text_equal(key, name, Equal.trans(Bool, String.eq(key, name), Value.find.eq(key, name), True{},
              Equal.sym(Bool, Value.find.eq(key, name), String.eq(key, name), Text.find_as_text(key, name)), e)) :
            {Shapes.has(_, names) == True{} : Bool}
          has))

# a name that isn't among the names isn't a member
def member_none(
  members: Value.Json,
  +names: List<&2, String>,
  +name: String,
  +only: {Walked.only(members, names) == True{} : Bool},
  +not: {Shapes.has(name, names) == False{} : Bool}
) -> {Check.member.in(members, name) == None{} : Maybe<&2, Value.Json>}:
  match members:
    case Value.JNil{}:
      {==}
    case Value.JPair{+key, +value, +more}:
      +held = {only : {Walked.only(Value.JPair{key, value, more}, names) == True{} : Bool}}
      member_none.on(key, value, more, names, name, Value.find.eq(key, name), {==},
        Bools.left(Shapes.has(key, names), Walked.only(more, Walked.without(key, names)), held), not,
        member_none(more, Walked.without(key, names), name,
          Bools.right(Shapes.has(key, names), Walked.only(more, Walked.without(key, names)), held),
          not_left(name, key, names, Shapes.has(name, Walked.without(key, names)), {==}, not)))
    case Value.JNull{}:
      not_both({Check.member.in(Value.JNull{}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JBool{+b}:
      not_both({Check.member.in(Value.JBool{b}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JNum{+b}:
      not_both({Check.member.in(Value.JNum{b}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JStr{+b}:
      not_both({Check.member.in(Value.JStr{b}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JArr{+b}:
      not_both({Check.member.in(Value.JArr{b}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JObj{+b}:
      not_both({Check.member.in(Value.JObj{b}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JCons{+b, +c}:
      not_both({Check.member.in(Value.JCons{b, c}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JSpan{+b, +c}:
      not_both({Check.member.in(Value.JSpan{b, c}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JBind{+b, +c, +d, +f}:
      not_both({Check.member.in(Value.JBind{b, c, d, f}, name) == None{} : Maybe<&2, Value.Json>}, only)

def gone.on(
  +taken: String,
  +first: String,
  same: Bool,
  +e: {String.eq(first, taken) == same : Bool},
  +more: List<&2, String>,
  +once: {Shapes.distinct(first <> more) == True{} : Bool},
  +rest: {Shapes.has(taken, Walked.without(taken, more)) == False{} : Bool}
) -> {Shapes.has(taken, Walked.without(taken, first <> more)) == False{} : Bool}:
  match same:
    case True{}:
      %Equal.sym(Bool, String.eq(first, taken), True{}, e) :
        {Shapes.has(taken, Bool.pick(List<&2, String>, _, more, first <> Walked.without(taken, more)))
          == False{} : Bool}
      %Text.text_equal(first, taken, e) : {Shapes.has(_, more) == False{} : Bool}
      Bools.not_true(Shapes.has(first, more),
        Bools.left(Bool.not(Shapes.has(first, more)), Shapes.distinct(more), once))
    case False{}:
      %Equal.sym(Bool, String.eq(first, taken), False{}, e) :
        {Shapes.has(taken, Bool.pick(List<&2, String>, _, more, first <> Walked.without(taken, more)))
          == False{} : Bool}
      %Equal.sym(Bool, String.eq(taken, first), False{},
          Equal.trans(Bool, String.eq(taken, first), String.eq(first, taken), False{},
            Text.same_back(taken, first), e)) :
        {Bool.or(_, Shapes.has(taken, Walked.without(taken, more))) == False{} : Bool}
      rest

# a name that was taken is not left, when no name came twice
def gone(
  +taken: String,
  names: List<&2, String>,
  +once: {Shapes.distinct(names) == True{} : Bool}
) -> {Shapes.has(taken, Walked.without(taken, names)) == False{} : Bool}:
  match names:
    case Nil{}:
      {==}
    case Con{+first, +more}:
      gone.on(taken, first, String.eq(first, taken), {==}, more, once,
        gone(taken, more, Bools.right(Bool.not(Shapes.has(first, more)), Shapes.distinct(more), once)))

def once_left.on(
  +taken: String,
  +first: String,
  same: Bool,
  +e: {String.eq(first, taken) == same : Bool},
  +more: List<&2, String>,
  +once: {Shapes.distinct(first <> more) == True{} : Bool},
  +rest: {Shapes.distinct(Walked.without(taken, more)) == True{} : Bool}
) -> {Shapes.distinct(Walked.without(taken, first <> more)) == True{} : Bool}:
  match same:
    case True{}:
      %Equal.sym(Bool, String.eq(first, taken), True{}, e) :
        {Shapes.distinct(Bool.pick(List<&2, String>, _, more, first <> Walked.without(taken, more))) == True{} : Bool}
      Bools.right(Bool.not(Shapes.has(first, more)), Shapes.distinct(more), once)
    case False{}:
      %Equal.sym(Bool, String.eq(first, taken), False{}, e) :
        {Shapes.distinct(Bool.pick(List<&2, String>, _, more, first <> Walked.without(taken, more))) == True{} : Bool}
      %Equal.sym(Bool, Shapes.has(first, Walked.without(taken, more)), False{},
          not_left(first, taken, more, Shapes.has(first, Walked.without(taken, more)), {==},
            Bools.not_true(Shapes.has(first, more),
              Bools.left(Bool.not(Shapes.has(first, more)), Shapes.distinct(more), once)))) :
        {Bool.and(Bool.not(_), Shapes.distinct(Walked.without(taken, more))) == True{} : Bool}
      rest

# and what is left has none twice either
def once_left(
  +taken: String,
  names: List<&2, String>,
  +once: {Shapes.distinct(names) == True{} : Bool}
) -> {Shapes.distinct(Walked.without(taken, names)) == True{} : Bool}:
  match names:
    case Nil{}:
      {==}
    case Con{+first, +more}:
      once_left.on(taken, first, String.eq(first, taken), {==}, more, once,
        once_left(taken, more, Bools.right(Bool.not(Shapes.has(first, more)), Shapes.distinct(more), once)))

def second_none.on(
  +key: String,
  +more: Value.Json,
  +name: String,
  same: Bool,
  +e: {Value.find.eq(key, name) == same : Bool},
  found: @e: {Value.find.eq(key, name) == True{} : Bool} ->{Check.member.in(more, name)  # noqa: S003
    == None{} : Maybe<&2,



    Value.Json>},
  +rest: {Check.second(more, name) == None{} : Maybe<&2, Value.Json>}
) -> {Check.second.on(same, more, name, _u => Check.second(more, name)) == None{} : Maybe<&2,
  Value.Json>}:
  match same:
    case True{}:
      found(e)
    case False{}:
      rest

# nor does any name come a second time
def second_none(
  members: Value.Json,
  +names: List<&2, String>,
  +name: String,
  +only: {Walked.only(members, names) == True{} : Bool},
  +once: {Shapes.distinct(names) == True{} : Bool}
) -> {Check.second(members, name) == None{} : Maybe<&2, Value.Json>}:
  match members:
    case Value.JNil{}:
      {==}
    case Value.JPair{+key, +value, +more}:
      +held = {only : {Walked.only(Value.JPair{key, value, more}, names) == True{} : Bool}}
      +others = {Bools.right(Shapes.has(key, names), Walked.only(more, Walked.without(key, names)), held)
        : {Walked.only(more, Walked.without(key, names)) == True{} : Bool}}
      second_none.on(key, more, name, Value.find.eq(key, name), {==},
        e => member_none(more, Walked.without(key, names), name, others,
          %Text.text_equal(key, name, Equal.trans(Bool, String.eq(key, name), Value.find.eq(key, name), True{},
              Equal.sym(Bool, Value.find.eq(key, name), String.eq(key, name), Text.find_as_text(key, name)), e)) :
            {Shapes.has(_, Walked.without(key, names)) == False{} : Bool}
          gone(key, names, once)), second_none(more, Walked.without(key, names), name, others,
            once_left(key, names, once)))
    case Value.JNull{}:
      not_both({Check.second(Value.JNull{}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JBool{+b}:
      not_both({Check.second(Value.JBool{b}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JNum{+b}:
      not_both({Check.second(Value.JNum{b}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JStr{+b}:
      not_both({Check.second(Value.JStr{b}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JArr{+b}:
      not_both({Check.second(Value.JArr{b}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JObj{+b}:
      not_both({Check.second(Value.JObj{b}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JCons{+b, +c}:
      not_both({Check.second(Value.JCons{b, c}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JSpan{+b, +c}:
      not_both({Check.second(Value.JSpan{b, c}, name) == None{} : Maybe<&2, Value.Json>}, only)
    case Value.JBind{+b, +c, +d, +f}:
      not_both({Check.second(Value.JBind{b, c, d, f}, name) == None{} : Maybe<&2, Value.Json>}, only)

def doubled_none(
  +members: Value.Json,
  looked: List<&2, String>,
  +names: List<&2, String>,
  +only: {Walked.only(members, names) == True{} : Bool},
  +once: {Shapes.distinct(names) == True{} : Bool}
) -> {I.doubled(Value.JObj{members}, looked) == [] : List<&2, Value.Json>}:
  match looked:
    case Nil{}:
      {==}
    case Con{+name, +more}:
      %Equal.sym(Maybe<&2, Value.Json>, Check.second(members, name), None{},
          second_none(members, names, name, only, once)) :
        {List.append(&2, Value.Json, Check.twice([Json.str(name), Json.str("body")], _),
          I.doubled(Value.JObj{members}, more)) == [] : List<&2, Value.Json>}
      doubled_none(members, more, names, only, once)

# --- the inputs as a record ---

# whether a reading is good
def is_good(-A: Data, read: Check.Read<A>) -> Bool:
  match read:
    case Check.Good{_}:
      True{}
    case Check.Wrong{_}:
      False{}

# a reading that is wrong is not a good one
def no_good(
  -A: Data,
  -G: Type,
  +errors: List<&2, Value.Json>,
  +value: A,
  +same: {Check.Wrong{errors} == Check.Good{value} : Check.Read<A>}
) -> G:
  not_both(G, Equal.cong(Check.Read<A>, Bool, r => is_good(A, r), Check.Wrong{errors}, Check.Good{value}, same))

# the one value of a list of one reading
def one_of(
  -A: Data,
  got: Check.Read<A>
) -> {Check.first(A, Check.cons(A, got, Check.Good{[]})) == got : Check.Read<A>}:
  match got:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

# what was read after errors was read, and there were none
def after_good(
  -A: Data,
  errors: List<&2, Value.Json>,
  got: Check.Read<A>,
  +value: A,
  +same: {Check.after(A, errors, got) == Check.Good{value} : Check.Read<A>}
) -> {got == Check.Good{value} : Check.Read<A>}:
  match errors got:
    case Nil{} Check.Good{_}:
      same
    case Nil{} Check.Wrong{_}:
      same
    case Con{+e, +es} Check.Good{+v}:
      no_good(A, {Check.Good{v} == Check.Good{value} : Check.Read<A>}, e <> es, value, same)
    case Con{+e, +es} Check.Wrong{+more}:
      no_good(A, {Check.Wrong{more} == Check.Good{value} : Check.Read<A>},
        List.append(&2, Value.Json, e <> es, more), value, same)

def left_of(
  -A: Data,
  -B: Data,
  read: Check.Read<Sigma<&2, &2, A, _ => B>>,
  other: Check.Read<A>
) -> Check.Read<A>:
  match read:
    case Check.Good{pair}:
      (one, _) = pair
      Check.Good{one}
    case Check.Wrong{_}:
      other

def right_of(
  -A: Data,
  -B: Data,
  read: Check.Read<Sigma<&2, &2, A, _ => B>>,
  other: Check.Read<B>
) -> Check.Read<B>:
  match read:
    case Check.Good{pair}:
      (_, two) = pair
      Check.Good{two}
    case Check.Wrong{_}:
      other

# two readings that are good together are each good
def both_good(
  -A: Data,
  -B: Data,
  one: Check.Read<A>,
  two: Check.Read<B>,
  +a: A,
  +b: B,
  +same: {Check.both(A, B, one, two) == Check.Good{(a, b)} : Check.Read<Sigma<&2, &2, A, _ => B>>}
) -> {one == Check.Good{a} : Check.Read<A>} & {two == Check.Good{b} : Check.Read<B>}:
  match one two:
    case Check.Good{+x} Check.Good{+y}:
      (Equal.cong(Check.Read<Sigma<&2, &2, A, _ => B>>, Check.Read<A>, r => left_of(A, B, r, Check.Good{x}),
          Check.Good{(x, y)}, Check.Good{(a, b)}, same),
        Equal.cong(Check.Read<Sigma<&2, &2, A, _ => B>>, Check.Read<B>, r => right_of(A, B, r, Check.Good{y}),
          Check.Good{(x, y)}, Check.Good{(a, b)}, same))
    case Check.Wrong{+xs} Check.Good{_}:
      no_good(Sigma<&2, &2, A, _ => B>, {Check.Wrong{xs} == Check.Good{a} : Check.Read<A>}
        & {two == Check.Good{b} : Check.Read<B>}, xs, (a, b), same)
    case Check.Good{_} Check.Wrong{+ys}:
      no_good(Sigma<&2, &2, A, _ => B>, {one == Check.Good{a} : Check.Read<A>}
        & {Check.Wrong{ys} == Check.Good{b} : Check.Read<B>}, ys, (a, b), same)
    case Check.Wrong{+xs} Check.Wrong{+ys}:
      no_good(Sigma<&2, &2, A, _ => B>, {Check.Wrong{xs} == Check.Good{a} : Check.Read<A>}
        & {Check.Wrong{ys} == Check.Good{b} : Check.Read<B>}, List.append(&2, Value.Json, xs, ys), (a, b), same)

# the reading of a record of the inputs at the body's way
def record(+inputs: List<&2, I.Input>, +json: Value.Json) -> Check.Read<S.Of(I.body.shape(inputs))>:
  Check.first(S.Of(I.body.shape(inputs)), Check.read(I.body.shape(inputs), [Check.At{[Json.str("body")], json}]))

# every input in the body, and at least one
def all_bodies(
  inputs: List<&2, I.Input>,
  +all: {I.body.all(inputs) == True{} : Bool}
) -> {bodies(inputs) == True{} : Bool}:
  match inputs:
    case Nil{}:
      not_both({bodies([]) == True{} : Bool}, all)
    case Con{I.Input{I.Body{}, _}, Nil{}}:
      {==}
    case Con{I.Input{I.Body{}, +field}, Con{+next, +more}}:
      all_bodies(next <> more, all)
    case Con{I.Input{I.Path{}, +field}, +more}:
      not_both({bodies(I.Input{I.Path{}, field} <> more) == True{} : Bool}, all)
    case Con{I.Input{I.Query{}, +field}, +more}:
      not_both({bodies(I.Input{I.Query{}, field} <> more) == True{} : Bool}, all)
    case Con{I.Input{I.Header{}, +field}, +more}:
      not_both({bodies(I.Input{I.Header{}, field} <> more) == True{} : Bool}, all)
    case Con{I.Input{I.Cookie{}, +field}, +more}:
      not_both({bodies(I.Input{I.Cookie{}, field} <> more) == True{} : Bool}, all)

# the names looked for in the body are the record's
def known_names(
  inputs: List<&2, I.Input>,
  +bodies: {bodies(inputs) == True{} : Bool}
) -> {I.names(I.Body{}, inputs) == Shapes.names(I.body.shape(inputs)) : List<&2, String>}:
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{I.Body{}, S.Field{+name, _, _, _}}, +more}:
      Equal.cong(List<&2, String>, List<&2, String>, xs => name <> xs, I.names(I.Body{}, more),
        Shapes.names(I.body.shape(more)), known_names(more, bodies))
    case Con{I.Input{I.Path{}, +field}, +more}:
      not_both({I.names(I.Body{}, I.Input{I.Path{}, field} <> more)
        == Shapes.names(I.body.shape(I.Input{I.Path{}, field} <> more)) : List<&2, String>}, bodies)
    case Con{I.Input{I.Query{}, +field}, +more}:
      not_both({I.names(I.Body{}, I.Input{I.Query{}, field} <> more)
        == Shapes.names(I.body.shape(I.Input{I.Query{}, field} <> more)) : List<&2, String>}, bodies)
    case Con{I.Input{I.Header{}, +field}, +more}:
      not_both({I.names(I.Body{}, I.Input{I.Header{}, field} <> more)
        == Shapes.names(I.body.shape(I.Input{I.Header{}, field} <> more)) : List<&2, String>}, bodies)
    case Con{I.Input{I.Cookie{}, +field}, +more}:
      not_both({I.names(I.Body{}, I.Input{I.Cookie{}, field} <> more)
        == Shapes.names(I.body.shape(I.Input{I.Cookie{}, field} <> more)) : List<&2, String>}, bodies)

# a record declared right names no field twice
def names_once(
  inputs: List<&2, I.Input>,
  +proper: {Shapes.proper(I.body.shape(inputs)) == True{} : Bool}
) -> {Shapes.distinct(Shapes.names(I.body.shape(inputs))) == True{} : Bool}:
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{_, S.Field{+name, _, _, +of}}, +more}:
      +rest = {I.body.shape(more) : S.Shape}
      +first = {Bools.left(Bool.and(Shapes.is_record(rest), Bool.not(Shapes.has(name, Shapes.names(rest)))),
        Bool.and(Shapes.proper(of), Shapes.proper(rest)), proper)
        : {Bool.and(Shapes.is_record(rest), Bool.not(Shapes.has(name, Shapes.names(rest)))) == True{} : Bool}}
      Bools.both(Bool.not(Shapes.has(name, Shapes.names(rest))), Shapes.distinct(Shapes.names(rest)),
        Bools.right(Shapes.is_record(rest), Bool.not(Shapes.has(name, Shapes.names(rest))), first),
        names_once(more, Bools.right(Shapes.proper(of), Shapes.proper(rest),
          Bools.right(Bool.and(Shapes.is_record(rest), Bool.not(Shapes.has(name, Shapes.names(rest)))),
            Bool.and(Shapes.proper(of), Shapes.proper(rest)), proper))))

# the end of a record says so of what is no object
def ended(
  +json: Value.Json,
  obj: Bool,
  +e: {Json.is_obj(json) == obj : Bool},
  +good: {record([], json) == Check.Good{Unit{}} : Check.Read<Unit>}
) -> {Json.is_obj(json) == True{} : Bool}:
  match obj:
    case True{}:
      e
    case False{}:
      +errors = {Check.no.record(Check.At{[Json.str("body")], json}) : List<&2, Value.Json>}
      no_good(Unit, {Json.is_obj(json) == True{} : Bool}, errors, Unit{},
        %e : {Check.first(Unit, Check.cons(Unit, Check.after(Unit, Check.none.if(_,
            _u => Check.no.record(Check.At{[Json.str("body")], json})), Check.Good{Unit{}}), Check.Good{[]}))
          == Check.Good{Unit{}} : Check.Read<Unit>}
        good)

def second_part(-P: Type, -Q: Type, both: P & Q) -> Q:
  (_, two) = both
  two

# a record that was read well was read of an object
def read_object(
  inputs: List<&2, I.Input>,
  +json: Value.Json,
  +value: S.Of(I.body.shape(inputs)),
  +good: {record(inputs, json) == Check.Good{value} : Check.Read<S.Of(I.body.shape(inputs))>}
) -> {Json.is_obj(json) == True{} : Bool}:
  match inputs value:
    case Nil{} Unit{}:
      ended(json, Json.is_obj(json), {==}, good)
    case Con{I.Input{_, S.Field{+name, +says, +presence, +of}}, +more} Tuple{+one, +others}:
      +way = {[Json.str("body")] : List<&2, Value.Json>}
      +named = {Json.str(name) <> way : List<&2, Value.Json>}
      +head = {Check.own.once(S.Of(of), presence, named, name, Check.member(json, name), Check.At{way, json},
          Check.read(of, Check.given(S.sent(presence, of), named, Check.member(json, name))))
        : Check.Read<S.Held(presence, S.Of(of))>}
      +tail = {record(more, json) : Check.Read<S.Of(I.body.shape(more))>}
      +both = {Check.both(S.Held(presence, S.Of(of)), S.Of(I.body.shape(more)), head, tail)
        : Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>>}
      +rest = {second_part({head == Check.Good{one} : Check.Read<S.Held(presence, S.Of(of))>},
        {tail == Check.Good{others} : Check.Read<S.Of(I.body.shape(more))>},
        both_good(S.Held(presence, S.Of(of)), S.Of(I.body.shape(more)), head, tail, one, others,
        Equal.trans(Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>>, both,
          Check.first(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>,
            Check.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>, both,
              Check.Good{[]})),
          Check.Good{(one, others)},
          Equal.sym(Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>>,
            Check.first(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>,
              Check.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>, both,
                Check.Good{[]})),
            both, one_of(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>, both)),
          good)))
        : {tail == Check.Good{others} : Check.Read<S.Of(I.body.shape(more))>}}
      read_object(more, json, others, rest)

# one of two that both hold
def first_part(-P: Type, -Q: Type, both: P & Q) -> P:
  (one, _) = both
  one

# the inputs of a record that was read well are gathered as it was read
def gathered(
  inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +json: Value.Json,
  +value: S.Of(I.body.shape(inputs)),
  +bodies: {bodies(inputs) == True{} : Bool},
  +object: {Json.is_obj(json) == True{} : Bool},
  +good: {record(inputs, json) == Check.Good{value} : Check.Read<S.Of(I.body.shape(inputs))>}
) -> {I.gather(inputs, I.Asked{path, query, headers, Some{json}})
  == Check.Good{I.body.given(inputs, value)}
    : Check.Read<I.Given(inputs)>}:
  match inputs value:
    case Nil{} Unit{}:
      {==}
    case Con{I.Input{I.Body{}, S.Field{+name, +says, +presence, +of}}, +more} Tuple{+one, +others}:
      +way = {[Json.str("body")] : List<&2, Value.Json>}
      +named = {Json.str(name) <> way : List<&2, Value.Json>}
      +got = {Check.member(json, name) : Maybe<&2, Value.Json>}
      +head = {Check.own.once(S.Of(of), presence, named, name, got, Check.At{way, json},
          Check.read(of, Check.given(S.sent(presence, of), named, got)))
        : Check.Read<S.Held(presence, S.Of(of))>}
      +tail = {record(more, json) : Check.Read<S.Of(I.body.shape(more))>}
      +both = {Check.both(S.Held(presence, S.Of(of)), S.Of(I.body.shape(more)), head, tail)
        : Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>>}
      +first = {first_part({head == Check.Good{one} : Check.Read<S.Held(presence, S.Of(of))>},
        {tail == Check.Good{others} : Check.Read<S.Of(I.body.shape(more))>},
        both_good(S.Held(presence, S.Of(of)), S.Of(I.body.shape(more)), head, tail, one, others,
        Equal.trans(Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>>, both,
          Check.first(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>,
            Check.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>, both,
              Check.Good{[]})),
          Check.Good{(one, others)},
          Equal.sym(Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>>,
            Check.first(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>,
              Check.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>, both,
                Check.Good{[]})),
            both, one_of(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>, both)),
          good)))
        : {head == Check.Good{one} : Check.Read<S.Held(presence, S.Of(of))>}}
      +rest = {second_part({head == Check.Good{one} : Check.Read<S.Held(presence, S.Of(of))>},
        {tail == Check.Good{others} : Check.Read<S.Of(I.body.shape(more))>},
        both_good(S.Held(presence, S.Of(of)), S.Of(I.body.shape(more)), head, tail, one, others,
        Equal.trans(Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>>, both,
          Check.first(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>,
            Check.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>, both,
              Check.Good{[]})),
          Check.Good{(one, others)},
          Equal.sym(Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>>,
            Check.first(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>,
              Check.cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>, both,
                Check.Good{[]})),
            both, one_of(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(I.body.shape(more))>, both)),
          good)))
        : {tail == Check.Good{others} : Check.Read<S.Of(I.body.shape(more))>}}
      +owned = {after_good(S.Held(presence, S.Of(of)), Check.repeated(named, json, name),
          Check.own(S.Of(of), presence, named, got, Check.At{way, json},
            Check.read(of, Check.given(S.sent(presence, of), named, got))), one, first)
        : {Check.own(S.Of(of), presence, named, got, Check.At{way, json},
            Check.read(of, Check.given(S.sent(presence, of), named, got))) == Check.Good{one}
          : Check.Read<S.Held(presence, S.Of(of))>}}
      +fielded = {%object : {Check.after(S.Held(presence, S.Of(of)),
            Bool.pick(List<&2, Value.Json>, _, Check.lacking(presence, named, got, json), []),
            Check.held(presence, S.Of(of), Check.read(of, Check.given(S.sent(presence, of), named, got))))
              == Check.Good{one}
          : Check.Read<S.Held(presence, S.Of(of))>}
        owned : {Check.field(presence, of, named, got, json) == Check.Good{one}
          : Check.Read<S.Held(presence, S.Of(of))>}}
      +quick = {Equal.trans(Check.Read<S.Held(presence, S.Of(of))>, Quick.field(presence, of, named, got, json),
          Check.field(presence, of, named, got, json), Check.Good{one},
          Facts.quick_field(presence, of, named, got, json), fielded)
        : {Quick.field(presence, of, named, got, json) == Check.Good{one}
          : Check.Read<S.Held(presence, S.Of(of))>}}
      +head = {Quick.field(presence, of, named, got, json) : Check.Read<S.Held(presence, S.Of(of))>}
      +tail = {I.gather(more, I.Asked{path, query, headers, Some{json}}) : Check.Read<I.Given(more)>}
      %Equal.sym(Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => I.Given(more)>>,
          Flat.both(S.Held(presence, S.Of(of)), I.Given(more), head, tail),
          Check.both(S.Held(presence, S.Of(of)), I.Given(more), head, tail),
          FlatFacts.both_same(S.Held(presence, S.Of(of)), I.Given(more), head, tail)) :
        {_ == Check.Good{(one, I.body.given(more, others))}
          : Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => I.Given(more)>>}
      %Equal.sym(Check.Read<S.Held(presence, S.Of(of))>, Quick.field(presence, of, named, got, json),
          Check.Good{one}, quick) :
        {Check.both(S.Held(presence, S.Of(of)), I.Given(more), _,
            I.gather(more, I.Asked{path, query, headers, Some{json}}))
          == Check.Good{(one, I.body.given(more, others))}
          : Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => I.Given(more)>>}
      %Equal.sym(Check.Read<I.Given(more)>, I.gather(more, I.Asked{path, query, headers, Some{json}}),
          Check.Good{I.body.given(more, others)},
          gathered(more, path, query, headers, json, others, bodies, object, rest)) :
        {Check.both(S.Held(presence, S.Of(of)), I.Given(more), Check.Good{one}, _)
          == Check.Good{(one, I.body.given(more, others))}
          : Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => I.Given(more)>>}
      {==}
    case Con{I.Input{I.Path{}, +field}, +more} +value:
      not_both({I.gather(I.Input{I.Path{}, field} <> more, I.Asked{path, query, headers, Some{json}})
        == Check.Good{I.body.given(I.Input{I.Path{}, field} <> more, value)}
        : Check.Read<I.Given(I.Input{I.Path{}, field} <> more)>}, bodies)
    case Con{I.Input{I.Query{}, +field}, +more} +value:
      not_both({I.gather(I.Input{I.Query{}, field} <> more, I.Asked{path, query, headers, Some{json}})
        == Check.Good{I.body.given(I.Input{I.Query{}, field} <> more, value)}
        : Check.Read<I.Given(I.Input{I.Query{}, field} <> more)>}, bodies)
    case Con{I.Input{I.Header{}, +field}, +more} +value:
      not_both({I.gather(I.Input{I.Header{}, field} <> more, I.Asked{path, query, headers, Some{json}})
        == Check.Good{I.body.given(I.Input{I.Header{}, field} <> more, value)}
        : Check.Read<I.Given(I.Input{I.Header{}, field} <> more)>}, bodies)
    case Con{I.Input{I.Cookie{}, +field}, +more} +value:
      not_both({I.gather(I.Input{I.Cookie{}, field} <> more, I.Asked{path, query, headers, Some{json}})
        == Check.Good{I.body.given(I.Input{I.Cookie{}, field} <> more, value)}
        : Check.Read<I.Given(I.Input{I.Cookie{}, field} <> more)>}, bodies)

# what a closed object of the inputs' record has
def only_of(
  inputs: List<&2, I.Input>,
  +members: Value.Json,
  +closed: {Walked.closed(I.body.shape(inputs), Value.JObj{members}) == True{} : Bool}
) -> {Walked.only(members, Shapes.names(I.body.shape(inputs))) == True{} : Bool}:
  match inputs:
    case Nil{}:
      closed
    case Con{I.Input{_, S.Field{_, _, _, _}}, _}:
      closed

def some(-A: Data, read: Walk.Took<A>) -> Bool:
  match read:
    case Walk.Took{_, Some{_}}:
      True{}
    case Walk.Took{_, None{}}:
      False{}

# gathered, with nothing to tell of
def took(
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +json: Value.Json,
  value: S.Of(I.body.shape(inputs)),
  +good: {I.gather(inputs, I.Asked{path, query, headers, Some{json}})  # noqa: S003
    == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>},
  +strays: {I.strays(json, I.names(I.Body{}, inputs)) == [] : List<&2, Value.Json>},
  +doubled: {I.doubled(json, I.names(I.Body{}, inputs)) == [] : List<&2, Value.Json>}
) -> {I.take(inputs, path, query, headers, Check.Good{json}, I.names(I.Body{}, inputs))
    == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}:
  %Equal.sym(Check.Read<I.Given(inputs)>, I.gather(inputs, I.Asked{path, query, headers, Some{json}}),
      Check.Good{I.body.given(inputs, value)}, good) :
    {I.before(I.Given(inputs), _, I.beyond(json, I.names(I.Body{}, inputs))) == Check.Good{I.body.given(inputs, value)}
      : Check.Read<I.Given(inputs)>}
  %Equal.sym(List<&2, Value.Json>, I.beyond(json, I.names(I.Body{}, inputs)),
      List.append(&2, Value.Json, I.strays(json, I.names(I.Body{}, inputs)),
        I.doubled(json, I.names(I.Body{}, inputs))),
      Flattened.beyond_same(json, I.names(I.Body{}, inputs))) :
    {I.before(I.Given(inputs), Check.Good{I.body.given(inputs, value)}, _) == Check.Good{I.body.given(inputs, value)}
      : Check.Read<I.Given(inputs)>}
  %Equal.sym(List<&2, Value.Json>, I.strays(json, I.names(I.Body{}, inputs)), [], strays) :
    {I.before(I.Given(inputs), Check.Good{I.body.given(inputs, value)}, List.append(&2, Value.Json, _,
        I.doubled(json, I.names(I.Body{}, inputs)))) == Check.Good{I.body.given(inputs, value)}
      : Check.Read<I.Given(inputs)>}
  %Equal.sym(List<&2, Value.Json>, I.doubled(json, I.names(I.Body{}, inputs)), [], doubled) :
    {I.before(I.Given(inputs), Check.Good{I.body.given(inputs, value)}, _) == Check.Good{I.body.given(inputs, value)}
      : Check.Read<I.Given(inputs)>}
  {==}

# --- the body the walk took ---

# an object with no member too many, none twice, has no member to tell of
def told_none(
  json: Value.Json,
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +value: S.Of(I.body.shape(inputs)),
  +bodies: {bodies(inputs) == True{} : Bool},
  +proper: {Shapes.proper(I.body.shape(inputs)) == True{} : Bool},
  +object: {Json.is_obj(json) == True{} : Bool},
  +closed: {Walked.closed(I.body.shape(inputs), json) == True{} : Bool},
  +good: {record(inputs, json) == Check.Good{value} : Check.Read<S.Of(I.body.shape(inputs))>}
) -> {I.take(inputs, path, query, headers, Check.Good{json}, I.names(I.Body{}, inputs))
    == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}:
  match json:
    case Value.JObj{+members}:
      +known = {known_names(inputs, bodies)
        : {I.names(I.Body{}, inputs) == Shapes.names(I.body.shape(inputs)) : List<&2, String>}}
      +only = {only_of(inputs, members, closed)
        : {Walked.only(members, Shapes.names(I.body.shape(inputs))) == True{} : Bool}}
      took(inputs, path, query, headers, Value.JObj{members}, value,
        gathered(inputs, path, query, headers, Value.JObj{members}, value, bodies, object, good),
        %Equal.sym(List<&2, String>, I.names(I.Body{}, inputs), Shapes.names(I.body.shape(inputs)), known) :
          {I.strays(members, _) == [] : List<&2, Value.Json>}
        strays_none(members, Shapes.names(I.body.shape(inputs)), Shapes.names(I.body.shape(inputs)), only,
          among_self(Shapes.names(I.body.shape(inputs)))),
        %Equal.sym(List<&2, String>, I.names(I.Body{}, inputs), Shapes.names(I.body.shape(inputs)), known) :
          {I.doubled(Value.JObj{members}, _) == [] : List<&2, Value.Json>}
        doubled_none(members, Shapes.names(I.body.shape(inputs)), Shapes.names(I.body.shape(inputs)), only,
          names_once(inputs, proper)))
    case Value.JNull{}:
      not_both({I.take(inputs, path, query, headers, Check.Good{Value.JNull{}}, I.names(I.Body{}, inputs))
        == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}, object)
    case Value.JBool{+b}:
      not_both({I.take(inputs, path, query, headers, Check.Good{Value.JBool{b}}, I.names(I.Body{}, inputs))
        == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}, object)
    case Value.JNum{+b}:
      not_both({I.take(inputs, path, query, headers, Check.Good{Value.JNum{b}}, I.names(I.Body{}, inputs))
        == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}, object)
    case Value.JStr{+b}:
      not_both({I.take(inputs, path, query, headers, Check.Good{Value.JStr{b}}, I.names(I.Body{}, inputs))
        == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}, object)
    case Value.JArr{+b}:
      not_both({I.take(inputs, path, query, headers, Check.Good{Value.JArr{b}}, I.names(I.Body{}, inputs))
        == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}, object)
    case Value.JNil{}:
      not_both({I.take(inputs, path, query, headers, Check.Good{Value.JNil{}}, I.names(I.Body{}, inputs))
        == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}, object)
    case Value.JCons{+b, +c}:
      not_both({I.take(inputs, path, query, headers, Check.Good{Value.JCons{b, c}}, I.names(I.Body{}, inputs))
        == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}, object)
    case Value.JPair{+b, +c, +d}:
      not_both({I.take(inputs, path, query, headers, Check.Good{Value.JPair{b, c, d}}, I.names(I.Body{}, inputs))
        == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}, object)
    case Value.JSpan{+b, +c}:
      not_both({I.take(inputs, path, query, headers, Check.Good{Value.JSpan{b, c}}, I.names(I.Body{}, inputs))
        == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}, object)
    case Value.JBind{+b, +c, +d, +f}:
      not_both({I.take(inputs, path, query, headers, Check.Good{Value.JBind{b, c, d, f}}, I.names(I.Body{}, inputs))
        == Check.Good{I.body.given(inputs, value)} : Check.Read<I.Given(inputs)>}, object)

# a text of no octets says nothing
def none_of_none(
  +tree: Held.Tree,
  +len: U32,
  +empty: {U32.is_zero(len) == True{} : Bool},
  +json: Value.Json,
  +parsed: {Json.parse_octets(len, Held.held(tree)) == Some{json} : Maybe<&2, Value.Json>}
) -> {True{} == False{} : Bool}:
  +zero = {Text.number_equal(len, 0, empty) : {len == 0 : U32}}
  +none = {Equal.trans(Maybe<&2, Value.Json>, Json.parse_octets(0, Held.held(tree)),
      Json.parse(Utf8.text(Octets.octets(0, Held.held(tree)))), None{}, JsonFacts.octets_read(0, Held.held(tree)),
      Equal.cong(List<&2, U32>, Maybe<&2, Value.Json>, xs => Json.parse(Utf8.text(xs)),
        Octets.octets(0, Held.held(tree)), [],
        JsonFacts.octets_none(Octets.peek(Held.held(tree), 0), 0)))
    : {Json.parse_octets(0, Held.held(tree)) == None{} : Maybe<&2, Value.Json>}}
  Equal.cong(Maybe<&2, Value.Json>, Bool, m => Maybe.is_none(&2, Value.Json, m), None{}, Some{json},
    Equal.trans(Maybe<&2, Value.Json>, None{}, Json.parse_octets(0, Held.held(tree)), Some{json},
      Equal.sym(Maybe<&2, Value.Json>, Json.parse_octets(0, Held.held(tree)), None{}, none),
      %zero : {Json.parse_octets(_, Held.held(tree)) == Some{json} : Maybe<&2, Value.Json>}
      parsed))

# an object's body is read as it is
def body_read(
  +len: U32,
  empty: Bool,
  +json: Value.Json,
  +tree: Held.Tree,
  +e: {U32.is_zero(len) == empty : Bool},
  +object: {Json.is_obj(json) == True{} : Bool},
  +parsed: {Json.parse_octets(len, Held.held(tree)) == Some{json} : Maybe<&2, Value.Json>}
) -> {I.body.at([Json.str("body")], empty, Some{json}) == Check.Good{json} : Check.Read<Value.Json>}:
  match empty:
    case True{}:
      not_both({I.body.at([Json.str("body")], True{}, Some{json}) == Check.Good{json} : Check.Read<Value.Json>},
        Equal.sym(Bool, True{}, False{}, none_of_none(tree, len, e, json, parsed)))
    case False{}:
      %Equal.sym(Bool, Json.is_obj(json), True{}, object) :
        {Check.after(Value.Json, Check.none.if(_, _u => Check.no.record(Check.At{[Json.str("body")], json})),
          Check.Good{json}) == Check.Good{json} : Check.Read<Value.Json>}
      {==}

# and it is what the body is read as, for inputs that are all in it
def body_for(
  inputs: List<&2, I.Input>,
  +json: Value.Json,
  +len: U32,
  +tree: Held.Tree,
  +clean: {U.holds(Octets.octets(len, Held.held(tree))) == True{} : Bool},
  +all: {I.body.all(inputs) == True{} : Bool},
  +object: {Json.is_obj(json) == True{} : Bool},
  +parsed: {Json.parse_octets(len, Held.held(tree)) == Some{json} : Maybe<&2, Value.Json>}
) -> {I.body.for(I.names(I.Body{}, inputs), Bytes.Bytes{len, Held.held(tree)}) == Check.Good{json}
    : Check.Read<Value.Json>}:
  match inputs:
    case Nil{}:
      not_both({I.body.for(I.names(I.Body{}, []), Bytes.Bytes{len, Held.held(tree)}) == Check.Good{json}
        : Check.Read<Value.Json>}, all)
    case Con{I.Input{I.Body{}, S.Field{_, _, _, _}}, _}:
      %Equal.sym(Maybe<&2, Value.Json>, I.body.parsed(len, U.scan(len, Held.held(tree))), Some{json},
          Parsed.clean(len, Held.held(tree), Some{json}, clean, parsed)) :
        {I.body.at([Json.str("body")], U32.is_zero(len), _) == Check.Good{json} : Check.Read<Value.Json>}
      body_read(len, U32.is_zero(len), json, tree, {==}, object, parsed)
    case Con{I.Input{I.Path{}, +field}, +more}:
      not_both({I.body.for(I.names(I.Body{}, I.Input{I.Path{}, field} <> more), Bytes.Bytes{len, Held.held(tree)})
        == Check.Good{json} : Check.Read<Value.Json>}, all)
    case Con{I.Input{I.Query{}, +field}, +more}:
      not_both({I.body.for(I.names(I.Body{}, I.Input{I.Query{}, field} <> more), Bytes.Bytes{len, Held.held(tree)})
        == Check.Good{json} : Check.Read<Value.Json>}, all)
    case Con{I.Input{I.Header{}, +field}, +more}:
      not_both({I.body.for(I.names(I.Body{}, I.Input{I.Header{}, field} <> more), Bytes.Bytes{len, Held.held(tree)})
        == Check.Good{json} : Check.Read<Value.Json>}, all)
    case Con{I.Input{I.Cookie{}, +field}, +more}:
      not_both({I.body.for(I.names(I.Body{}, I.Input{I.Cookie{}, field} <> more), Bytes.Bytes{len, Held.held(tree)})
        == Check.Good{json} : Check.Read<Value.Json>}, all)

# a reading whose value there is, is good
def from_good(
  -A: Data,
  got: Check.Read<A>,
  +value: A,
  +read: {Walked.good(A, got) == Some{value} : Maybe<&2, A>}
) -> {got == Check.Good{value} : Check.Read<A>}:
  match got:
    case Check.Good{+x}:
      Equal.cong(Maybe<&2, A>, Check.Read<A>, m => Check.Good{Maybe.default(&2, A, m, x)}, Some{x}, Some{value},
        read)
    case Check.Wrong{_}:
      not_both({got == Check.Good{value} : Check.Read<A>},
        Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is_some(&2, A, m), None{}, Some{value}, read))

def said_good(
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  +tree: Held.Tree,
  +clean: {U.holds(Octets.octets(len, Held.held(tree))) == True{} : Bool},
  +value: S.Of(I.body.shape(inputs)),
  +json: Value.Json,
  +all: {I.body.all(inputs) == True{} : Bool},
  +proper: {Shapes.proper(I.body.shape(inputs)) == True{} : Bool},
  +parsed: {Json.parse_octets(len, Held.held(tree)) == Some{json} : Maybe<&2, Value.Json>},
  +closed: {Walked.closed(I.body.shape(inputs), json) == True{} : Bool},
  +good: {record(inputs, json) == Check.Good{value} : Check.Read<S.Of(I.body.shape(inputs))>}
) -> {Check.Good{I.body.given(inputs, value)} == I.given.tree(inputs, path, query, headers,
    Bytes.Bytes{len, Held.held(tree)}) : Check.Read<I.Given(inputs)>}:
  +known = {I.names(I.Body{}, inputs) : List<&2, String>}
  +object = {read_object(inputs, json, value, good) : {Json.is_obj(json) == True{} : Bool}}
  %Equal.sym(Check.Read<Value.Json>, I.body.for(known, Bytes.Bytes{len, Held.held(tree)}), Check.Good{json},
      body_for(inputs, json, len, tree, clean, all, object, parsed)) :
    {Check.Good{I.body.given(inputs, value)} == I.take(inputs, path, query, headers, _, known)
      : Check.Read<I.Given(inputs)>}
  Equal.sym(Check.Read<I.Given(inputs)>, I.take(inputs, path, query, headers, Check.Good{json}, known),
    Check.Good{I.body.given(inputs, value)},
    told_none(json, inputs, path, query, headers, value, all_bodies(inputs, all), proper, object, closed, good))

def said_of(
  closed: Bool,
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  +tree: Held.Tree,
  +clean: {U.holds(Octets.octets(len, Held.held(tree))) == True{} : Bool},
  +value: S.Of(I.body.shape(inputs)),
  +json: Value.Json,
  +shut: {Walked.closed(I.body.shape(inputs), json) == closed : Bool},
  +all: {I.body.all(inputs) == True{} : Bool},
  +proper: {Shapes.proper(I.body.shape(inputs)) == True{} : Bool},
  +parsed: {Json.parse_octets(len, Held.held(tree)) == Some{json} : Maybe<&2, Value.Json>},
  +read: {Walked.of(closed, I.body.shape(inputs), [Json.str("body")], json) == Some{value} : Maybe<&2,  # noqa: S003
    S.Of(I.body.shape(inputs))>}
) -> {Check.Good{I.body.given(inputs, value)} == I.given.tree(inputs, path, query, headers,
    Bytes.Bytes{len, Held.held(tree)}) : Check.Read<I.Given(inputs)>}:
  match closed:
    case False{}:
      not_both({Check.Good{I.body.given(inputs, value)} == I.given.tree(inputs, path, query, headers,
        Bytes.Bytes{len, Held.held(tree)}) : Check.Read<I.Given(inputs)>},
        Equal.cong(Maybe<&2, S.Of(I.body.shape(inputs))>, Bool,
          m => Maybe.is_some(&2, S.Of(I.body.shape(inputs)), m), None{}, Some{value}, read))
    case True{}:
      said_good(inputs, path, query, headers, len, tree, clean, value, json, all, proper, parsed, shut,
        Equal.trans(Check.Read<S.Of(I.body.shape(inputs))>, record(inputs, json),
          Quick.value(I.body.shape(inputs), [Json.str("body")], json), Check.Good{value},
          Equal.sym(Check.Read<S.Of(I.body.shape(inputs))>,
            Quick.value(I.body.shape(inputs), [Json.str("body")], json), record(inputs, json),
            Facts.quick_value(I.body.shape(inputs), [Json.str("body")], json)),
          from_good(S.Of(I.body.shape(inputs)), Quick.value(I.body.shape(inputs), [Json.str("body")], json),
            value, read)))

# the values of a route's inputs that the walk took are those the body read as a value gives
def said(
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  +tree: Held.Tree,
  +clean: {U.holds(Octets.octets(len, Held.held(tree))) == True{} : Bool},
  +value: S.Of(I.body.shape(inputs)),
  +all: {I.body.all(inputs) == True{} : Bool},
  +proper: {Shapes.proper(I.body.shape(inputs)) == True{} : Bool},
  parsed: Maybe<&2, Value.Json>,
  +e: {Json.parse_octets(len, Held.held(tree)) == parsed : Maybe<&2, Value.Json>},
  +read: {Walked.reading(I.body.shape(inputs), [Json.str("body")], parsed) == Some{value} : Maybe<&2,  # noqa: S003
    S.Of(I.body.shape(inputs))>}
) -> {Check.Good{I.body.given(inputs, value)} == I.given.tree(inputs, path, query, headers,
    Bytes.Bytes{len, Held.held(tree)}) : Check.Read<I.Given(inputs)>}:
  match parsed:
    case None{}:
      not_both({Check.Good{I.body.given(inputs, value)} == I.given.tree(inputs, path, query, headers,
        Bytes.Bytes{len, Held.held(tree)}) : Check.Read<I.Given(inputs)>},
        Equal.cong(Maybe<&2, S.Of(I.body.shape(inputs))>, Bool,
          m => Maybe.is_some(&2, S.Of(I.body.shape(inputs)), m), None{}, Some{value}, read))
    case Some{+json}:
      said_of(Walked.closed(I.body.shape(inputs), json), inputs, path, query, headers, len, tree, clean, value, json,
        {==}, all, proper, e, read)

# a shape declared otherwise is not walked
def walked_proper(
  +shape: S.Shape,
  +len: U32,
  +tree: Held.Tree,
  -left: Array<U32>,
  +value: S.Of(shape),
  proper: Bool,
  +e: {Shapes.proper(shape) == proper : Bool},
  +walked: {Walk.read.on(proper, shape, len, Held.held(tree))  # noqa: S003
    == Walk.Took{left, Some{value}} : Walk.Took<S.Of(shape)>}
) -> {Shapes.proper(shape) == True{} : Bool}:
  match proper:
    case True{}:
      e
    case False{}:
      not_both({Shapes.proper(shape) == True{} : Bool},
        Equal.cong(Walk.Took<S.Of(shape)>, Bool, t => some(S.Of(shape), t), Walk.Took{Held.held(tree), None{}},
          Walk.Took{left, Some{value}}, walked))

# --- the walk ---

# a walk that took a value
def walked_some(
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  +tree: Held.Tree,
  +clean: {U.holds(Octets.octets(len, Held.held(tree))) == True{} : Bool},
  left: Array<U32>,
  +value: S.Of(I.body.shape(inputs)),
  +all: {I.body.all(inputs) == True{} : Bool},
  +walked: {Walk.read(I.body.shape(inputs), len, Held.held(tree))  # noqa: S003
    == Walk.Took{left, Some{value}} : Walk.Took<S.Of(I.body.shape(inputs))>}
) -> {Check.Good{I.body.given(inputs, value)} == I.given.tree(inputs, path, query, headers,
    Bytes.Bytes{len, Held.held(tree)}) : Check.Read<I.Given(inputs)>}:
  +shape = {I.body.shape(inputs) : S.Shape}
  said(inputs, path, query, headers, len, tree, clean, value, all,
    walked_proper(shape, len, tree, left, value, Shapes.proper(shape), {==}, walked),
    Json.parse_octets(len, Held.held(tree)), {==},
    Walks.walked_is_reading(shape, len, Held.held(tree), [Json.str("body")], left, value, walked))

# what was walked, or what is read where the walk took nothing
def walked_same(
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  +tree: Held.Tree,
  +clean: {U.holds(Octets.octets(len, Held.held(tree))) == True{} : Bool},
  +all: {I.body.all(inputs) == True{} : Bool},
  took: Walk.Took<S.Of(I.body.shape(inputs))>,
  +walked: {Walk.read(I.body.shape(inputs), len, Held.held(tree))  # noqa: S003
    == took : Walk.Took<S.Of(I.body.shape(inputs))>}
) -> {I.given.walked(inputs, path, query, headers, len, took)
  == I.given.tree(inputs, path, query, headers,
    Bytes.Bytes{len, Held.held(tree)}) : Check.Read<I.Given(inputs)>}:
  match took:
    case Walk.Took{left, Some{+value}}:
      walked_some(inputs, path, query, headers, len, tree, clean, left, value, all, walked)
    case Walk.Took{left, None{}}:
      %Equal.sym(Array<U32>, left, Held.held(tree),
          Walks.walk_leaves_words(I.body.shape(inputs), len, Held.held(tree), left, None{}, walked)) :
        {I.given.tree(inputs, path, query, headers, Bytes.Bytes{len, _}) == I.given.tree(inputs, path, query,
          headers, Bytes.Bytes{len, Held.held(tree)}) : Check.Read<I.Given(inputs)>}
      {==}

# by what the octets say
def scanned_same(
  ok: Bool,
  +inputs: List<&2, I.Input>,
  +all: {I.body.all(inputs) == True{} : Bool},
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  +tree: Held.Tree,
  +e: {U.holds(Octets.octets(len, Held.held(tree))) == ok : Bool}
) -> {I.given.scanned(inputs, path, query, headers, len, (Held.held(tree), ok))
    == I.given.tree(inputs, path, query, headers,
      Bytes.Bytes{len, Held.held(tree)}) : Check.Read<I.Given(inputs)>}:
  match ok:
    case True{}:
      walked_same(inputs, path, query, headers, len, tree, e, all,
        Walk.read(I.body.shape(inputs), len, Held.held(tree)), {==})
    case False{}:
      {==}

# by whether the body is walked
def walk_same(
  all: Bool,
  +inputs: List<&2, I.Input>,
  +e: {I.body.all(inputs) == all : Bool},
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  +tree: Held.Tree
) -> {I.given.walk(all, inputs, path, query, headers, Bytes.Bytes{len, Held.held(tree)})
    == I.given.tree(inputs, path, query, headers,
      Bytes.Bytes{len, Held.held(tree)}) : Check.Read<I.Given(inputs)>}:
  match all:
    case True{}:
      %Equal.sym(Array<U32> & Bool, U.scan(len, Held.held(tree)),
          (Held.held(tree), U.holds(Octets.octets(len, Held.held(tree)))), Scanned.held(len, tree)) :
        {I.given.scanned(inputs, path, query, headers, len, _)
          == I.given.tree(inputs, path, query, headers, Bytes.Bytes{len, Held.held(tree)})
            : Check.Read<I.Given(inputs)>}
      scanned_same(U.holds(Octets.octets(len, Held.held(tree))), inputs, e, path, query, headers, len, tree, {==})
    case False{}:
      {==}

# of a body whose words some data says
def given_held(
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  +tree: Held.Tree
) -> {I.given(inputs, path, query, headers, Bytes.Bytes{len, Held.held(tree)})
    == I.given.tree(inputs, path, query, headers,
      Bytes.Bytes{len, Held.held(tree)}) : Check.Read<I.Given(inputs)>}:
  walk_same(I.body.all(inputs), inputs, {==}, path, query, headers, len, tree)

def given_words(
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  +len: U32,
  -words: Array<U32>,
  held: Held.Held(words)
) -> {I.given(inputs, path, query, headers, Bytes.Bytes{len, words})
    == I.given.tree(inputs, path, query, headers,
      Bytes.Bytes{len, words}) : Check.Read<I.Given(inputs)>}:
  (+tree, same) = held
  %same : {I.given(inputs, path, query, headers, Bytes.Bytes{len, _})
    == I.given.tree(inputs, path, query, headers, Bytes.Bytes{len, _}) : Check.Read<I.Given(inputs)>}
  given_held(inputs, path, query, headers, len, tree)

# the values of a route's inputs are those of its body read as a value first
def given_same(
  +inputs: List<&2, I.Input>,
  +path: List<&2, Qs.Kv()>,
  +query: List<&2, Qs.Kv()>,
  +headers: List<&2, Http.Header>,
  octets: Bytes.Bytes
) -> {I.given(inputs, path, query, headers, octets)
  == I.given.tree(inputs, path, query, headers, octets)
    : Check.Read<I.Given(inputs)>}:
  match octets:
    case Bytes.Bytes{+len, words}:
      given_words(inputs, path, query, headers, len, words, Held.is_held(words))
