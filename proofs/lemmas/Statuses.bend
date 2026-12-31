# Facts on statuses as numbers and as the document writes them.
import Base
import 0x1e8eeff0ecfeaa56788a575ea7eb0cdc/src/object.bend as Object
import 0x1e8eeff0ecfeaa56788a575ea7eb0cdc/src/number.bend as N
import 0x1e8eeff0ecfeaa56788a575ea7eb0cdc/src/facts/bools.bend as Bools
import 0x1e8eeff0ecfeaa56788a575ea7eb0cdc/src/facts/digits.bend as Digits
import 0x1e8eeff0ecfeaa56788a575ea7eb0cdc/src/facts/text.bend as Text

# the number a text said
def size.of(said: N.Size) -> U32:
  match said:
    case N.Size{value}:
      value
    case _:
      0

# a number is itself
law number_same:
  for +status: U32
  {U32.is_eq(status, status) == True{} : Bool}

# by the cases of status, with word_same
def number_same(status):
  match status:
    case U32{+word}:
      Equal.cong(Cmp, Bool, xx => Cmp.is_eq(xx), Word.cmp(32n, word, word),
        EQ{}, Text.word_same(32n, word))

# statuses written the same are the same
law written_same:
  for +one: U32
  for +two: U32
  for +same: {String.eq(N.digits(one), N.digits(two)) == True{} : Bool}
  {one == two : U32}

# the digits of a status say it (ezschema's own_back)
def written_same(one, two, same):
  +digits = {Text.text_equal(N.digits(one), N.digits(two), same)
    : {N.digits(one) == N.digits(two) : String}}
  +said = {Equal.trans(N.Size, N.Size{one},
    N.number(N.digits(one), N.Unread{}), N.Size{two},
    Equal.sym(N.Size, N.number(N.digits(one), N.Unread{}), N.Size{one},
      Digits.own_back(one)),
    Equal.trans(N.Size, N.number(N.digits(one), N.Unread{}),
      N.number(N.digits(two), N.Unread{}), N.Size{two},
      Equal.cong(String, N.Size, xx => N.number(xx, N.Unread{}), N.digits(one),
        N.digits(two), digits), Digits.own_back(two)))
    : {N.Size{one} == N.Size{two} : N.Size}}
  Equal.cong(N.Size, U32, xx => size.of(xx), N.Size{one}, N.Size{two}, said)

# the other way round
law apart_back:
  for +one: U32
  for +two: U32
  for +other: {U32.is_eq(one, two) == False{} : Bool}
  {U32.is_eq(two, one) == False{} : Bool}

# by the cases of whether they are the same
law apart_back.on:
  for +same: Bool
  for +one: U32
  for +two: U32
  for +seen: {U32.is_eq(two, one) == same : Bool}
  for +other: {U32.is_eq(one, two) == False{} : Bool}
  {same == False{} : Bool}

def apart_back.on(same, one, two, seen, other):
  match same:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(
        Equal.trans(Bool, False{}, U32.is_eq(one, two), True{},
          Equal.sym(Bool, U32.is_eq(one, two), False{}, other),
          Equal.trans(Bool, U32.is_eq(one, two), U32.is_eq(one, one), True{},
            Equal.cong(U32, Bool, xx => U32.is_eq(one, xx), two, one,
              Text.number_equal(two, one, seen)), number_same(one)))))

def apart_back(one, two, other):
  apart_back.on(U32.is_eq(two, one), one, two, {==}, other)

# statuses that differ are written so
law written_apart:
  for +one: U32
  for +two: U32
  for +other: {U32.is_eq(one, two) == False{} : Bool}
  {String.eq(N.digits(one), N.digits(two)) == False{} : Bool}

# by the cases of whether they are written the same
law written_apart.on:
  for +same: Bool
  for +one: U32
  for +two: U32
  for +seen: {String.eq(N.digits(one), N.digits(two)) == same : Bool}
  for +other: {U32.is_eq(one, two) == False{} : Bool}
  {same == False{} : Bool}

def written_apart.on(same, one, two, seen, other):
  match same:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.impossible(
        Equal.trans(Bool, False{}, U32.is_eq(one, two), True{},
          Equal.sym(Bool, U32.is_eq(one, two), False{}, other),
          Equal.trans(Bool, U32.is_eq(one, two), U32.is_eq(one, one), True{},
            Equal.cong(U32, Bool, xx => U32.is_eq(one, xx), two, one,
              Equal.sym(U32, one, two, written_same(one, two, seen))),
            number_same(one)))))

def written_apart(one, two, other):
  written_apart.on(String.eq(N.digits(one), N.digits(two)), one, two, {==},
    other)

# nothing after a list leaves it
law append_none:
  for +members: List<&2, Object.Member()>
  {List.append(&2, Object.Member(), members, Nil{}) == members
    : List<&2, Object.Member()>}

def append_none(members):
  match members:
    case Nil{}:
      {==}
    case Con{+member, +more}:
      Equal.cong(List<&2, Object.Member()>, List<&2, Object.Member()>,
        xx => member <> xx, List.append(&2, Object.Member(), more, Nil{}), more,
        append_none(more))
