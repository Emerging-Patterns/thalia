# The text of a query, cut at its parameters: `:name`, outside of quotes.
import Base

# a parameter and the text after it, up to the next one
type Slot is Data:
  Slot{name: String, after: String}

# a text: a name when it starts inside of one, what follows, and the rest
type Cut is Data:
  Cut{name: String, after: String, slots: List<&2, Slot>}

# where in a text a character is: in the text itself, between quotes, at the
# colon of a parameter or in its name
type Place is Data:
  Plain{}
  Quoted{}
  Colon{}
  Named{}

# whether a character may start a name
def starts(+char: Char) -> Bool:
  Bool.or(Char.is_alpha(char), Char.is_eq(char, '_'))

# whether it may go on with one
def goes_on(+char: Char) -> Bool:
  Bool.or(starts(char), Char.is_digit(char))

# whether a text starts with a name
def opens(rest: String) -> Bool:
  match rest:
    case SNil{}:
      False{}
    case SCon{+char, _}:
      starts(char)

# the place of a quote, of the colon before a name, or of any other character
def entered(quote: Bool, colon: Bool) -> Place:
  match quote colon:
    case True{} _:
      Quoted{}
    case False{} True{}:
      Colon{}
    case False{} False{}:
      Plain{}

# the place of a character that is not in a name or between quotes; `opens` is
# whether a name follows it
def enter(+char: Char, opens: Bool) -> Place:
  entered(Char.is_eq(char, '\''), Bool.and(Char.is_eq(char, ':'), opens))

# the place of a character, by that of the one before it
def step(before: Place, +char: Char, opens: Bool) -> Place:
  match before:
    case Plain{}:
      enter(char, opens)
    case Quoted{}:
      Bool.pick(Place, Char.is_eq(char, '\''), Plain{}, Quoted{})
    case Colon{}:
      Bool.pick(Place, goes_on(char), Named{}, enter(char, opens))
    case Named{}:
      Bool.pick(Place, goes_on(char), Named{}, enter(char, opens))

# a character in front of what follows it
def put(place: Place, char: Char, rest: Cut) -> Cut:
  match place rest:
    case Named{} Cut{name, after, slots}:
      Cut{SCon{char, name}, after, slots}
    case Colon{} Cut{name, after, slots}:
      Cut{"", "", Slot{name, after} <> slots}
    case _ Cut{name, after, slots}:
      Cut{"", SCon{char, String.append(name, after)}, slots}

# a text from here on
def cut.on(txt: String, before: Place) -> Cut:
  match txt:
    case SNil{}:
      Cut{"", "", Nil{}}
    case SCon{+char, +rest}:
      +place = step(before, char, opens(rest))
      put(place, char, cut.on(rest, place))

# a text, cut at its parameters
def cut(txt: String) -> Cut:
  cut.on(txt, Plain{})

# whether every quote is closed
def closed(txt: String, open: Bool) -> Bool:  # noqa: L001 tested (tests/uncompiled.sh)
  match txt:
    case SNil{}:
      Bool.not(open)
    case SCon{char, rest}:
      closed(rest, Bool.xor(open, Char.is_eq(char, '\'')))

# the names of some parameters
def names(slots: List<&2, Slot>) -> List<&2, String>:  # noqa: L001 the names that Q.trouble's laws are about
  match slots:
    case Nil{}:
      Nil{}
    case Con{Slot{name, _}, more}:
      name <> names(more)

# the parameters of a text, in order, each as often as it comes
def used(txt: Cut) -> List<&2, String>:  # noqa: L001 the names that Q.trouble's laws are about
  Cut{_, _, slots} = txt
  names(slots)
