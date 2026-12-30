# Whether a route is declared right. What is wrong shows in the error of the
# compiler, so that a route there is has none of it.
import Base
import ./shape.bend as S
import ./input.bend as I

# whether a list has a text
def has(+name: String, names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      False{}
    case Con{other, more}:
      Bool.or(String.eq(name, other), has(name, more))

# whether no text of a list comes twice
def distinct(names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      True{}
    case Con{+name, +more}:
      Bool.and(Bool.not(has(name, more)), distinct(more))

# whether every text of one list is in the other
def within(some: List<&2, String>, +all: List<&2, String>) -> Bool:
  match some:
    case Nil{}:
      True{}
    case Con{+name, more}:
      Bool.and(has(name, all), within(more, all))

# --- shapes ---

# the names of a record's fields
def names(shape: S.Shape) -> List<&2, String>:
  match shape:
    case S.Row{name, _, _, _, rest}:
      name <> names(rest)
    case _:
      Nil{}

# whether this is a record, as `record` makes one
def is_record(shape: S.Shape) -> Bool:
  match shape:
    case S.End{}:
      True{}
    case S.Row{_, _, _, _, _}:
      True{}
    case _:
      False{}

# whether the fields of every record in a shape have different names
def proper(shape: S.Shape) -> Bool:
  match shape:
    case S.Many{of}:
      proper(of)
    case S.Opt{of}:
      proper(of)
    case S.Named{_, of}:
      proper(of)
    case S.Row{+name, _, _, of, +rest}:
      Bool.and(Bool.and(is_record(rest), Bool.not(has(name, names(rest)))),
        Bool.and(proper(of), proper(rest)))
    case _:
      True{}

# whether the shapes of these inputs are
def proper.all(inputs: List<&2, I.Input>) -> Bool:
  match inputs:
    case Nil{}:
      True{}
    case Con{I.Input{_, S.Field{_, _, _, shape}}, more}:
      Bool.and(proper(shape), proper.all(more))

# --- a path ---

# whether a part of a path is an input: `{id}`
def is_slot(+part: String) -> Bool:
  Bool.and(String.starts_with(part, "{"), String.ends_with(part, "}"))

# its name
def slot(+part: String) -> String:
  String.take(String.drop(part, 1n), Nat.sub(String.length(part), 2n))

# the names of the inputs in a path
def slots(parts: List<&2, String>) -> List<&2, String>:
  match parts:
    case Nil{}:
      Nil{}
    case Con{+part, more}:
      I.with(String, is_slot(part), slot(part), slots(more))

# --- a route ---

# the first thing that is wrong, if one is
def first(
  checks: List<&2, Sigma<&2, &2, Bool, _ => String>>
) -> Maybe<&2, String>:
  match checks:
    case Nil{}:
      None{}
    case Con{(True{}, _), more}:
      first(more)
    case Con{(False{}, why), _}:
      Some{why}

# what has to be so of a route of this path, with these inputs and this
# answer, and what is wrong when it isn't
def checks(
  path: String,
  +inputs: List<&2, I.Input>,
  answer: S.Shape
) -> List<&2, Sigma<&2, &2, Bool, _ => String>>:
  +slots = slots(String.split(path, '/'))
  +named = I.names(I.Path{}, inputs)
  [(within(slots, named), "a {name} in the path has no path input"),
    (within(named, slots), "a path input has no {name} in the path"),
    (distinct(slots), "a {name} comes twice in the path"),
    (distinct(named), "two path inputs have the same name"),
    (distinct(I.names(I.Query{}, inputs)),
      "two query inputs have the same name"),
    (distinct(I.names(I.Body{}, inputs)), "two body inputs have the same name"),
    (proper.all(inputs), "a record in an input has two fields of one name"),
    (proper(answer), "a record in the answer has two fields of one name")]

# what is wrong with such a route
def trouble(
  path: String,
  +inputs: List<&2, I.Input>,
  answer: S.Shape
) -> Maybe<&2, String>:
  first(checks(path, inputs, answer))
