# A query with no trouble (src/query.bend, `trouble`) has a parameter declared
# for every `:name` in its text, and a `:name` for every parameter declared. Its
# quotes are closed, its parameters and its columns are records in which a name
# comes once, and a column's name can stand in the text as it is. One
# with trouble has a type of its own that nothing takes (main.bend, `Fits`), so
# it doesn't compile: none is ever sent with a parameter that is missing or
# that goes nowhere.
import Base
import 0x9000fd9d37549081c57d5c41e5f2a061/src/shape.bend as S
import 0x9000fd9d37549081c57d5c41e5f2a061/src/declared.bend as Declared
import ../src/query.bend as Q

# LAW: every name in the text is a parameter's
law used_is_asked:
  for +asks: S.Shape
  for +gives: S.Shape
  for +used: List<&2, String>
  for +closed: Bool
  for +name: String
  for +fits: {Q.trouble(asks, gives, used, closed) == None{}
    : Maybe<&2, String>}
  for +there: {Declared.has(name, used) == True{} : Bool}
  {Declared.has(name, Q.names(asks)) == True{} : Bool}

# LAW: and every parameter's name is in the text
law asked_is_used:
  for +asks: S.Shape
  for +gives: S.Shape
  for +used: List<&2, String>
  for +closed: Bool
  for +name: String
  for +fits: {Q.trouble(asks, gives, used, closed) == None{}
    : Maybe<&2, String>}
  for +there: {Declared.has(name, Q.names(asks)) == True{} : Bool}
  {Declared.has(name, used) == True{} : Bool}

# LAW: every quote in the text is closed
law quotes_are_closed:
  for +asks: S.Shape
  for +gives: S.Shape
  for +used: List<&2, String>
  for +closed: Bool
  for +fits: {Q.trouble(asks, gives, used, closed) == None{}
    : Maybe<&2, String>}
  {closed == True{} : Bool}

# LAW: the parameters are a record, and no two have the same name
law parameters_come_once:
  for +asks: S.Shape
  for +gives: S.Shape
  for +used: List<&2, String>
  for +closed: Bool
  for +fits: {Q.trouble(asks, gives, used, closed) == None{}
    : Maybe<&2, String>}
  {Bool.and(Declared.is_record(Q.bare(asks)), Declared.proper(asks)) == True{} : Bool}

# LAW: a row is a record
law rows_are_records:
  for +asks: S.Shape
  for +gives: S.Shape
  for +used: List<&2, String>
  for +closed: Bool
  for +fits: {Q.trouble(asks, gives, used, closed) == None{}
    : Maybe<&2, String>}
  {Declared.is_record(Q.bare(gives)) == True{} : Bool}

# LAW: no two columns have the same name
law columns_come_once:
  for +asks: S.Shape
  for +gives: S.Shape
  for +used: List<&2, String>
  for +closed: Bool
  for +fits: {Q.trouble(asks, gives, used, closed) == None{}
    : Maybe<&2, String>}
  {Declared.proper(gives) == True{} : Bool}

# LAW: a column's name is letters, digits and _
law columns_are_plain:
  for +asks: S.Shape
  for +gives: S.Shape
  for +used: List<&2, String>
  for +closed: Bool
  for +fits: {Q.trouble(asks, gives, used, closed) == None{}
    : Maybe<&2, String>}
  {Q.are_plain(Q.names(gives)) == True{} : Bool}
