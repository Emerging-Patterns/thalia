# An input in the path of a route is always there when the route is found, and
# never empty: a route whose path has no `{name}` for one of its path inputs
# doesn't compile, nor does one with a `{name}` that no input is for.
import Base
import ezhttp@0.36.0.0/src/qs.bend as Qs
import 0x4990ea05bd667d86f68d4f6b5688c2ff/src/shape.bend as S
import 0x4990ea05bd667d86f68d4f6b5688c2ff/src/declared.bend as Shapes
import ./defs/Texts.bend as Texts
import ../src/input.bend as I
import ../src/declared.bend as Declared
import ../src/route.bend as R

# LAW: a path that is a route's has a text for each of its path inputs
law path_given:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +parts: List<&2, String>
  for +pairs: List<&2, Qs.Kv()>
  for +name: String
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  for +found: {R.slots(String.split(path, '/'), parts) == Some{pairs}
    : Maybe<&2, List<&2, Qs.Kv()>>}
  for +input: {Shapes.has(name, I.names(I.Path{}, inputs)) == True{} : Bool}
  {Texts.some_text(Qs.get(pairs, name)) == True{} : Bool}
