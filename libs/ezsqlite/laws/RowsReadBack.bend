# Rows whose columns hold some records are read as those records, all of them
# and in order: for every record, however deep. A row that isn't as declared is
# told (ezschema's laws/WrongValuesAreTold.bend), never read as something else.
#
# A column of texts holds a text by being it, and null is nothing in any column.
# In the column of a field that is optional and nullable it is that null,
# Some{None}: a column is always there, so such a field of a row is never None
# (laws/defs/Columns.bend, `stored`). A field that may be left out is read from
# its column as an optional one is: NULL is how a row leaves it out.
# Every other holds a value by its JSON, however that is spelled.
#
# also rests on: ezschema's laws/WrittenValuesReadBack.bend; for a column of
# JSON, ezjson's laws/PrintRoundTrips.bend, that a text says the JSON it was
# printed from. What isn't proven but tested is SQLite's part: that a row's
# columns are the ones asked for (src/query.bend, `columns`), as many as the
# record has fields, and that `json_quote` and `json` give the JSON of what is
# in them. For a number by its digits that is the number, not its spelling:
# 12.40 in a REAL column is 12.4.
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import ../src/reply.bend as R
import 0x378b2040883422522511f5be27114c6b/src/shape.bend as S
import 0x378b2040883422522511f5be27114c6b/src/declared.bend as Declared
import ../src/query.bend as Q
import ../src/rows.bend as Rows
import ./defs/Columns.bend as Columns

# LAW: a column of texts says the text that is in it, whatever that is
law text_as_it_is:
  for +txt: String
  {Rows.said(Q.Txt{}, Rows.Has{txt}) == Some{Value.JStr{txt}}
    : Maybe<&2, Value.Json>}

# LAW: a null in any column says null
law null_is_nothing:
  for +kept: Q.Kept
  {Rows.said(kept, Rows.Null{}) == Some{Value.JNull{}}
    : Maybe<&2, Value.Json>}

# LAW: rows that hold some records are read as them, up to as many as asked for
law rows_back:
  for +most: Nat
  for +gives: S.Shape
  for +rows: List<&2, S.Of(gives)>
  for +coming: Columns.Coming()
  for +proper: {Declared.proper(gives) == True{} : Bool}
  for hold: Columns.All(gives, rows, coming)
  {Columns.read(most, gives, Nil{}, coming)
    == Done{List.take(&2, S.Of(gives), rows, most)}
    : R.Reply(List<&2, S.Of(gives)>)}
