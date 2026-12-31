# A query: what it asks for, what it gives and its SQL. Its parameters go to
# SQLite as one JSON object. A row comes back a column a field: a text as it is,
# and anything else as JSON in a text.
#
# Trusted, not proved: that SQLite's `->>`, `->`, `json` and `json_quote` take a
# value out of JSON and put it there as it is.
import Base
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/shape.bend as S
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/declared.bend as Declared
import ./text.bend as Text

# whether rows are read, or changed
type Does is Data:
  Reads{}
  Changes{}

# `asks` is a record of its parameters, `gives` one of a row's columns.
#
# `Never` is of nothing, as nothing is Empty. It is there for the compiler: a
# type that holds itself is kept behind one word, another has each of its parts
# kept apart, and a function, a list of queries too, can't be built with more
# than 247 words at hand. Without it `open` took no more than 41 queries
type Query is Data:  # noqa: L001 its constructors only name things
  Query{does: Does, asks: S.Shape, gives: S.Shape, txt: Text.Cut}
  Never{gone: Empty, of: Query}

# whether a query reads or changes
def does(query: Query) -> Does:  # noqa: L001 a field of Query
  match query:
    case Query{does, _, _, _}:
      does
    case Never{gone, _}:
      match gone:

# what a query asks for
def asks(query: Query) -> S.Shape:  # noqa: L001 a field of Query
  match query:
    case Query{_, asks, _, _}:
      asks
    case Never{gone, _}:
      match gone:

# what each of its rows has
def gives(query: Query) -> S.Shape:  # noqa: L001 a field of Query
  match query:
    case Query{_, _, gives, _}:
      gives
    case Never{gone, _}:
      match gone:

# a shape without the name that it may have
def bare(shape: S.Shape) -> S.Shape:
  match shape:
    case S.Named{_, of}:
      bare(of)
    case S.Strict{of}:
      bare(of)
    case shape:
      shape

# the names of a record's fields
def names(shape: S.Shape) -> List<&2, String>:
  Declared.names(bare(shape))

# the field of a name
def field(shape: S.Shape, +name: String) -> List<&2, S.Field>:  # noqa: L001 tested (tests/values.bend)
  match shape:
    case S.Row{+other, says, presence, of, rest}:
      Bool.pick(List<&2, S.Field>, String.eq(other, name),  # noqa: C003 a record has a few names
        [S.Field{other, says, presence, of}], field(rest, name))
    case _:
      Nil{}

# those of some names, in this order
def fields(+shape: S.Shape, names: List<&2, String>) -> List<&2, S.Field>:  # noqa: L001 tested (tests/values.bend)
  match names:
    case Nil{}:
      Nil{}
    case Con{name, more}:
      List.append(&2, S.Field, field(bare(shape), name), fields(shape, more))

# --- the SQL ---

# how a value is in a column: as a text, a number, 1 or 0, or as JSON in a text
type Kept is Data:
  Txt{}
  Num{}
  Bit{}
  Json{}

# how the values of a shape are in a column
def kept(shape: S.Shape) -> Kept:
  match shape:
    case S.Opt{of}:
      kept(of)
    case S.Named{_, of}:
      kept(of)
    case S.Str{}:
      Txt{}
    case S.One{_}:
      Txt{}
    case S.Formed{_}:
      Txt{}
    case S.Whole{_, _}:
      Num{}
    case S.Signed{_, _}:
      Num{}
    case S.Dec{}:
      Num{}
    case S.Flag{}:
      Bit{}
    case _:
      Json{}

# a parameter: a member of the JSON object that is `?1`, or of another one
def member(kept: Kept, json: String, name: String) -> String:  # noqa: L001 SQL: tested (tests/values.bend)
  match kept:
    case Json{}:
      "nullif(" ++ json ++ "->'$.\"" ++ name ++ "\"','null')"
    case _:
      "(" ++ json ++ "->>'$.\"" ++ name ++ "\"')"

# a column as a row gives it. In brackets a name is a column's or an error; in
# "" one that no column has is taken for a text, and the answer is the name
def column(kept: Kept, +name: String) -> String:  # noqa: L001 SQL: tested (tests/values.bend)
  match kept:
    case Txt{}:
      "[" ++ name ++ "]"
    case Num{}:
      "json_quote([" ++ name ++ "])"
    case Bit{}:
      "CASE [" ++ name ++ "] WHEN 0 THEN 'false' WHEN 1 THEN 'true' ELSE "
        ++ "json_quote([" ++ name ++ "]) END"
    case Json{}:
      "json([" ++ name ++ "])"

# a record's columns
def columns(shape: S.Shape) -> List<&2, String>:  # noqa: L001 SQL: tested (tests/values.bend)
  match shape:
    case S.Row{name, _, _, of, rest}:
      column(kept(of), name) <> columns(rest)
    case _:
      Nil{}

# how a record keeps the field of a name
def kept.in(shape: S.Shape, +name: String) -> Kept:
  match shape:
    case S.Row{other, _, _, of, rest}:
      Bool.pick(Kept, String.eq(other, name), kept(of), kept.in(rest, name))  # noqa: C003,U003 a record has a few names
    case _:
      Json{}

# a text with its parameters in place
def filled(slots: List<&2, Text.Slot>, +asks: S.Shape) -> String:  # noqa: L001 SQL: tested (tests/values.bend)
  match slots:
    case Nil{}:
      ""
    case Con{Text.Slot{+name, after}, more}:
      member(kept.in(asks, name), "?1", name) ++ after ++ filled(more, asks)

# the text of a query with its parameters in place
def body(txt: Text.Cut, asks: S.Shape) -> String:  # noqa: L001 SQL: tested (tests/values.bend)
  Text.Cut{_, after, slots} = txt
  after ++ filled(slots, bare(asks))

# what a query answers of each row, when it gives any of it
def answers(  # noqa: L001 SQL: tested (tests/values.bend)
  before: String,
  columns: List<&2, String>,
  none: String
) -> String:
  match columns:
    case Nil{}:
      none
    case columns:
      before ++ String.join(columns, ",")

# a query as SQLite gets it
def sql(query: Query) -> String:  # noqa: L001 SQL: tested (tests/values.bend)
  match query:
    case Query{Reads{}, asks, gives, txt}:
      answers("SELECT ", columns(bare(gives)), "SELECT 1") ++ " FROM ("
        ++ body(txt, asks) ++ ")"
    case Query{Changes{}, asks, gives, txt}:
      body(txt, asks) ++ answers(" RETURNING ", columns(bare(gives)), "")
    case Never{gone, _}:
      match gone:

# --- inserts ---

# each name between two texts
def wrapped(  # noqa: L001 SQL: tested (tests/values.bend)
  +before: String,
  names: List<&2, String>,
  +after: String
) -> List<&2, String>:
  match names:
    case Nil{}:
      Nil{}
    case Con{name, more}:
      (before ++ name ++ after) <> wrapped(before, more, after)

# a record's fields as members of each `value` of a JSON array
def members(shape: S.Shape) -> List<&2, String>:  # noqa: L001 SQL: tested (tests/values.bend)
  match shape:
    case S.Row{name, _, _, of, rest}:
      member(kept(of), "value", name) <> members(rest)
    case _:
      Nil{}

# how an insert starts
def into(table: String, names: List<&2, String>) -> String:  # noqa: L001 SQL: tested (tests/values.bend)
  "INSERT INTO [" ++ table ++ "] ("
    ++ String.join(wrapped("[", names, "]"), ",") ++ ") "

# the text that inserts a record
def insert(  # noqa: L001 SQL: tested (tests/values.bend)
  table: String,
  +names: List<&2, String>,
  tail: String
) -> String:
  into(table, names) ++ "VALUES ("
    ++ String.join(wrapped(":", names, ""), ",") ++ ") " ++ tail

# the text that inserts all of `:rows`
def insert_all(table: String, +row: S.Shape, tail: String) -> String:  # noqa: L001 SQL: tested (tests/values.bend)
  into(table, names(row)) ++ "SELECT " ++ String.join(members(bare(row)), ",")
    ++ " FROM json_each(:rows) WHERE true " ++ tail

# --- whether it is declared right ---

# whether a name is letters, digits and `_`
def is_plain(name: String) -> Bool:
  match name:
    case SNil{}:
      True{}
    case SCon{+char, name}:
      Bool.and(Text.goes_on(char), is_plain(name))

# whether all of them are
def are_plain(names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      True{}
    case Con{name, more}:
      Bool.and(is_plain(name), are_plain(more))

# what is said of the first name that the others lack
def lacks(
  some: List<&2, String>,
  +all: List<&2, String>,
  +before: String,
  +after: String
) -> Maybe<&2, String>:
  match some:
    case Nil{}:
      None{}
    case Con{+name, more}:
      Bool.pick(Maybe<&2, String>, Declared.has(name, all),  # noqa: C003 a record has a few names
        lacks(more, all, before, after), Some{before ++ name ++ after})

# what is said when it isn't so
def unless(so: Bool, why: String) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, so, None{}, Some{why})

# the first of two reasons
def or(one: Maybe<&2, String>, two: Maybe<&2, String>) -> Maybe<&2, String>:
  match one:
    case None{}:
      two
    case one:
      one

# what is wrong with the records of a query, or its quotes
def trouble.rest(
  +asks: S.Shape,
  +gives: S.Shape,
  closed: Bool
) -> Maybe<&2, String>:
  or(unless(closed, "a quote in the text is not closed"),
    or(unless(Bool.and(Declared.is_record(bare(asks)), Declared.proper(asks)),
        "two parameters have the same name"),
      or(unless(Declared.is_record(bare(gives)), "a row is no record"),
        or(unless(Declared.proper(gives), "two columns have the same name"),
          unless(are_plain(names(gives)),
            "a column's name has more than letters, digits and _")))))

def trouble.more(
  +asks: S.Shape,
  +gives: S.Shape,
  +used: List<&2, String>,
  closed: Bool
) -> Maybe<&2, String>:
  or(lacks(names(asks), used, "the text has no :", ""),
    trouble.rest(asks, gives, closed))

# what is wrong with a query of these parameters, columns and names in its text
def trouble(
  +asks: S.Shape,
  +gives: S.Shape,
  +used: List<&2, String>,
  closed: Bool
) -> Maybe<&2, String>:
  or(lacks(used, names(asks), ":", " in the text is no parameter"),
    trouble.more(asks, gives, used, closed))
