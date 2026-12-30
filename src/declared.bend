# Whether a route is declared right. What is wrong shows in the error of the
# compiler, so that a route there is has none of it.
import Base
import 0xbb8941e8be1e8ac1c86d6581d97b5d51/src/shape.bend as S
import 0xbb8941e8be1e8ac1c86d6581d97b5d51/src/declared.bend as Shapes
import ./input.bend as I

# whether every text of one list is in the other
def within(some: List<&2, String>, +all: List<&2, String>) -> Bool:
  match some:
    case Nil{}:
      True{}
    case Con{+name, more}:
      Bool.and(Shapes.has(name, all), within(more, all))

# --- shapes ---

# whether the shapes of these inputs are
def proper.all(inputs: List<&2, I.Input>) -> Bool:
  match inputs:
    case Nil{}:
      True{}
    case Con{I.Input{_, S.Field{_, _, _, shape}}, more}:
      Bool.and(Shapes.proper(shape), proper.all(more))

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

# these texts in small letters
def small(texts: List<&2, String>) -> List<&2, String>:
  match texts:
    case Nil{}:
      Nil{}
    case Con{txt, more}:
      String.to_lower(txt) <> small(more)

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
    (Shapes.distinct(slots), "a {name} comes twice in the path"),
    (Shapes.distinct(named), "two path inputs have the same name"),
    (Shapes.distinct(I.names(I.Query{}, inputs)),
      "two query inputs have the same name"),
    (Shapes.distinct(I.names(I.Body{}, inputs)),
      "two body inputs have the same name"),
    (Shapes.distinct(small(I.names(I.Header{}, inputs))),
      "two header inputs have the same name"),
    (proper.all(inputs), "a record in an input has two fields of one name"),
    (Shapes.proper(answer), "a record in the answer has two fields of one name")]

# what is wrong with such a route
def trouble(
  path: String,
  +inputs: List<&2, I.Input>,
  answer: S.Shape
) -> Maybe<&2, String>:
  first(checks(path, inputs, answer))
