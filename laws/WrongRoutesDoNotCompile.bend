# A route that compiles is declared right: each `{name}` in its path is a path
# input and each path input is in the path, no two of its path, query or body
# inputs have the same name, nor two of its header inputs, whatever letters it
# is in, nor have two fields of a record in an input or in the answer. For any
# other route a handler would have to be of a type that nothing is of,
# RouteDeclaredWrong, and the compiler shows it with the reason.
# So is a handler that takes other values than the route's inputs, or answers
# another, no function of the type it should have.
import Base
import 0xbb8941e8be1e8ac1c86d6581d97b5d51/src/shape.bend as S
import 0xbb8941e8be1e8ac1c86d6581d97b5d51/src/declared.bend as Shapes
import ../main.bend as T
import ../src/input.bend as I
import ../src/declared.bend as Declared

# LAW: the handler of a route that is declared right takes its inputs and
# answers its answer
law right_handler:
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  {T.Handler(None{}, inputs, answer)
    == I.Takes(inputs, IO(T.Reply<S.Of(answer)>)) : Type}

# LAW: that of one that is declared wrong is of a type for the reason
law wrong_handler:
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +why: String
  {T.Handler(Some{why}, inputs, answer) == T.RouteDeclaredWrong<why> : Type}

# LAW: which nothing is of
law nothing_is_wrong:
  for -why: String
  for none: T.RouteDeclaredWrong<why>
  Empty

# LAW: the inputs in a path are the path inputs
law path_right:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  ({Declared.within(Declared.slots(String.split(path, '/')),
      I.names(I.Path{}, inputs)) == True{} : Bool}
    & {Declared.within(I.names(I.Path{}, inputs),
      Declared.slots(String.split(path, '/'))) == True{} : Bool})

# LAW: no name comes twice in a place
law names_right:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  ({Shapes.distinct(Declared.slots(String.split(path, '/'))) == True{} : Bool}
    & ({Shapes.distinct(I.names(I.Path{}, inputs)) == True{} : Bool}
      & ({Shapes.distinct(I.names(I.Query{}, inputs)) == True{} : Bool}
        & ({Shapes.distinct(I.names(I.Body{}, inputs)) == True{} : Bool}
          & {Shapes.distinct(Declared.small(I.names(I.Header{}, inputs)))
            == True{} : Bool}))))

# LAW: nor in a record
law records_right:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  ({Declared.proper.all(inputs) == True{} : Bool}
    & {Shapes.proper(answer) == True{} : Bool})
