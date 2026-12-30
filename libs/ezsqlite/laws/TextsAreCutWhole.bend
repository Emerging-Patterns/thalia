# The text of a query is cut at its parameters and nowhere else, and nothing of
# it is lost, added or changed: put together again it is the same text, for
# every text. That the SQL then has a parameter's value in each `:name`'s place
# is src/query.bend's `body`, which no law here covers: it is tested.
import Base
import ./defs/Texts.bend as Texts
import ../src/text.bend as Text

# LAW: a text that was cut and put together again is that text
law cut_whole:
  for +txt: String
  {Texts.joined(Text.cut(txt)) == txt : String}

# the name that a cut starts inside of
def name(cut: Text.Cut) -> String:
  Text.Cut{name, _, _} = cut
  name

# LAW: it doesn't start inside of a name, which would be left out of the SQL
law starts_outside:
  for +txt: String
  {name(Text.cut(txt)) == "" : String}
