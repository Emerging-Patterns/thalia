# proofs of laws/QueriesNameWhatTheyAsk.bend
import Base
import 0xc259229dd9d8f2f10981fa3924ee5729/src/facts/bools.bend as Bools
import 0xc259229dd9d8f2f10981fa3924ee5729/src/facts/text.bend as Text
import 0xc259229dd9d8f2f10981fa3924ee5729/src/declared.bend as Declared
import 0xc259229dd9d8f2f10981fa3924ee5729/src/shape.bend as S
import ../src/query.bend as Q
import ../laws/QueriesNameWhatTheyAsk.bend as Laws

# a reason is not none
law no_reason:
  for why: String
  for hh: {Some{why} == None{} : Maybe<&2, String>}
  Empty

def is_some(some: Maybe<&2, String>) -> Type:
  match some:
    case None{}:
      Empty
    case Some{_}:
      Unit

def no_reason(why, hh):
  %hh : is_some(_)
  Unit{}

# with no reason from two, there is none from either
law or_one:
  for +one: Maybe<&2, String>
  for +two: Maybe<&2, String>
  for hh: {Q.or(one, two) == None{} : Maybe<&2, String>}
  {one == None{} : Maybe<&2, String>}

def or_one(one, two, hh):
  match one:
    case None{}:
      {==}
    case Some{_}:
      hh

law or_two:
  for +one: Maybe<&2, String>
  for +two: Maybe<&2, String>
  for hh: {Q.or(one, two) == None{} : Maybe<&2, String>}
  {two == None{} : Maybe<&2, String>}

def or_two(one, two, hh):
  match one:
    case None{}:
      hh
    case Some{+why}:
      Empty.absurd({two == None{} : Maybe<&2, String>}, no_reason(why, hh))

# when nothing is said of a first name, the others have it
law first_there:
  for +there: Bool
  for +rest: Maybe<&2, String>
  for +why: String
  for hh: {Bool.pick(Maybe<&2, String>, there, rest, Some{why}) == None{}
    : Maybe<&2, String>}
  {there == True{} : Bool}

def first_there(there, rest, why, hh):
  match there:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, no_reason(why, hh))

law rest_none:
  for +there: Bool
  for +rest: Maybe<&2, String>
  for +why: String
  for hh: {Bool.pick(Maybe<&2, String>, there, rest, Some{why}) == None{}
    : Maybe<&2, String>}
  {rest == None{} : Maybe<&2, String>}

def rest_none(there, rest, why, hh):
  match there:
    case True{}:
      hh
    case False{}:
      Empty.absurd({rest == None{} : Maybe<&2, String>}, no_reason(why, hh))

# a name that is the first one or among the rest is among the others
law one_there:
  for +name: String
  for +first: String
  for +all: List<&2, String>
  for +same: Bool
  for +is_same: {String.eq(name, first) == same : Bool}
  for +more: Bool
  for +first_in: {Declared.has(first, all) == True{} : Bool}
  for rest_in: {more == True{} : Bool} -> {Declared.has(name, all) == True{}
    : Bool}
  for hh: {Bool.or(same, more) == True{} : Bool}
  {Declared.has(name, all) == True{} : Bool}

def one_there(name, first, all, same, is_same, more, first_in, rest_in, hh):
  match same:
    case True{}:
      Equal.trans(Bool, Declared.has(name, all), Declared.has(first, all),
        True{}, Equal.cong(String, Bool, xx => Declared.has(xx, all), name,
          first, Text.text_equal(name, first, is_same)), first_in)
    case False{}:
      rest_in(hh)

# when nothing is said of some names, the others have them all
law none_lacks:
  for +some: List<&2, String>
  for +all: List<&2, String>
  for +before: String
  for +after: String
  for +name: String
  for +none: {Q.lacks(some, all, before, after) == None{} : Maybe<&2, String>}
  for +there: {Declared.has(name, some) == True{} : Bool}
  {Declared.has(name, all) == True{} : Bool}

def none_lacks(some, all, before, after, name, none, there):
  match some:
    case Nil{}:
      Empty.absurd({Declared.has(name, all) == True{} : Bool},
        Bools.impossible(there))
    case Con{+first, +more}:
      one_there(name, first, all, String.eq(name, first), {==},
        Declared.has(name, more),
        first_there(Declared.has(first, all), Q.lacks(more, all, before, after),
          before ++ first ++ after, none),
        xx => none_lacks(more, all, before, after, name,
          rest_none(Declared.has(first, all), Q.lacks(more, all, before, after),
            before ++ first ++ after, none), xx), there)

def Laws.used_is_asked(asks, gives, used, closed, name, fits, there):
  none_lacks(used, Q.names(asks), ":", " in the text is no parameter", name,
    or_one(Q.lacks(used, Q.names(asks), ":", " in the text is no parameter"),
      Q.trouble.more(asks, gives, used, closed), fits), there)

def Laws.asked_is_used(asks, gives, used, closed, name, fits, there):
  none_lacks(Q.names(asks), used, "the text has no :", "", name,
    or_one(Q.lacks(Q.names(asks), used, "the text has no :", ""),
      Q.trouble.rest(asks, gives, closed),
      or_two(Q.lacks(used, Q.names(asks), ":", " in the text is no parameter"),
        Q.trouble.more(asks, gives, used, closed), fits)), there)

# what is said of the quotes, the parameters, a row and its columns, one by one
def of.quotes(closed: Bool) -> Maybe<&2, String>:
  Q.unless(closed, "a quote in the text is not closed")

def of.asks(+asks: S.Shape) -> Maybe<&2, String>:
  Q.unless(Bool.and(Declared.is_record(Q.bare(asks)), Declared.proper(asks)),
    "two parameters have the same name")

def of.row(gives: S.Shape) -> Maybe<&2, String>:
  Q.unless(Declared.is_record(Q.bare(gives)), "a row is no record")

def of.once(gives: S.Shape) -> Maybe<&2, String>:
  Q.unless(Declared.proper(gives), "two columns have the same name")

def of.names(gives: S.Shape) -> Maybe<&2, String>:
  Q.unless(Q.are_plain(Q.names(gives)),
    "a column's name has more than letters, digits and _")

def of.columns(+gives: S.Shape) -> Maybe<&2, String>:
  Q.or(of.once(gives), of.names(gives))

def of.gives(+gives: S.Shape) -> Maybe<&2, String>:
  Q.or(of.row(gives), of.columns(gives))

def of.records(+asks: S.Shape, +gives: S.Shape) -> Maybe<&2, String>:
  Q.or(of.asks(asks), of.gives(gives))

# without trouble, nothing is said of any of them
law rest_none_said:
  for +asks: S.Shape
  for +gives: S.Shape
  for +used: List<&2, String>
  for +closed: Bool
  for +fits: {Q.trouble(asks, gives, used, closed) == None{}
    : Maybe<&2, String>}
  {Q.or(of.quotes(closed), of.records(asks, gives)) == None{}
    : Maybe<&2, String>}

def rest_none_said(asks, gives, used, closed, fits):
  or_two(Q.lacks(Q.names(asks), used, "the text has no :", ""),
    Q.trouble.rest(asks, gives, closed),
    or_two(Q.lacks(used, Q.names(asks), ":", " in the text is no parameter"),
      Q.trouble.more(asks, gives, used, closed), fits))

law records_none_said:
  for +asks: S.Shape
  for +gives: S.Shape
  for +used: List<&2, String>
  for +closed: Bool
  for +fits: {Q.trouble(asks, gives, used, closed) == None{}
    : Maybe<&2, String>}
  {of.records(asks, gives) == None{} : Maybe<&2, String>}

def records_none_said(asks, gives, used, closed, fits):
  or_two(of.quotes(closed), of.records(asks, gives),
    rest_none_said(asks, gives, used, closed, fits))

law gives_none_said:
  for +asks: S.Shape
  for +gives: S.Shape
  for +used: List<&2, String>
  for +closed: Bool
  for +fits: {Q.trouble(asks, gives, used, closed) == None{}
    : Maybe<&2, String>}
  {of.gives(gives) == None{} : Maybe<&2, String>}

def gives_none_said(asks, gives, used, closed, fits):
  or_two(of.asks(asks), of.gives(gives),
    records_none_said(asks, gives, used, closed, fits))

law columns_none_said:
  for +asks: S.Shape
  for +gives: S.Shape
  for +used: List<&2, String>
  for +closed: Bool
  for +fits: {Q.trouble(asks, gives, used, closed) == None{}
    : Maybe<&2, String>}
  {of.columns(gives) == None{} : Maybe<&2, String>}

def columns_none_said(asks, gives, used, closed, fits):
  or_two(of.row(gives), of.columns(gives),
    gives_none_said(asks, gives, used, closed, fits))

# what nothing is said against is so
law is_so:
  for +so: Bool
  for +why: String
  for hh: {Q.unless(so, why) == None{} : Maybe<&2, String>}
  {so == True{} : Bool}

def is_so(so, why, hh):
  first_there(so, None{}, why, hh)

def Laws.quotes_are_closed(asks, gives, used, closed, fits):
  is_so(closed, "a quote in the text is not closed",
    or_one(of.quotes(closed), of.records(asks, gives),
      rest_none_said(asks, gives, used, closed, fits)))

def Laws.parameters_come_once(asks, gives, used, closed, fits):
  is_so(Bool.and(Declared.is_record(Q.bare(asks)), Declared.proper(asks)),
    "two parameters have the same name",
    or_one(of.asks(asks), of.gives(gives),
      records_none_said(asks, gives, used, closed, fits)))

def Laws.rows_are_records(asks, gives, used, closed, fits):
  is_so(Declared.is_record(Q.bare(gives)), "a row is no record",
    or_one(of.row(gives), of.columns(gives),
      gives_none_said(asks, gives, used, closed, fits)))

def Laws.columns_come_once(asks, gives, used, closed, fits):
  is_so(Declared.proper(gives), "two columns have the same name",
    or_one(of.once(gives), of.names(gives),
      columns_none_said(asks, gives, used, closed, fits)))

def Laws.columns_are_plain(asks, gives, used, closed, fits):
  is_so(Q.are_plain(Q.names(gives)),
    "a column's name has more than letters, digits and _",
    or_two(of.once(gives), of.names(gives),
      columns_none_said(asks, gives, used, closed, fits)))
