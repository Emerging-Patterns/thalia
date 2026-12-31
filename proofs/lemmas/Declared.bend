# What is so of a route that is declared right.
import Base
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/shape.bend as S
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/facts/bools.bend as Bools
import 0x3e40c7e98308d1ed90d9a24a963ff959/src/declared.bend as Shapes
import ../../src/input.bend as I
import ../../src/declared.bend as Declared
import ./Fine.bend as Fine

# whether the check at a place holds
def holds(
  checks: List<&2, Sigma<&2, &2, Bool, _ => String>>,
  place: Nat
) -> Bool:
  match checks place:
    case Nil{} _:
      True{}
    case Con{Tuple{ok, _}, _} 0n:
      ok
    case Con{_, more} 1n+place:
      holds(more, place)

# whether anything is wrong
def is_wrong(why: Maybe<&2, String>) -> Bool:
  match why:
    case None{}:
      False{}
    case Some{_}:
      True{}

# with nothing wrong, every check holds
law all_hold:
  for +checks: List<&2, Sigma<&2, &2, Bool, _ => String>>
  for +place: Nat
  for +sound: {Declared.first(checks) == None{} : Maybe<&2, String>}
  {holds(checks, place) == True{} : Bool}

def all_hold(checks, place, sound):
  match checks place:
    case Nil{} _:
      {==}
    case Con{Tuple{True{}, _}, _} 0n:
      {==}
    case Con{Tuple{True{}, +why}, +more} 1n+(+pp):
      all_hold(more, pp, sound)
    case Con{Tuple{False{}, +why}, +more} +place:
      Empty.absurd({holds((False{}, why) <> more, place) == True{} : Bool},
        Bools.absurd(Equal.cong(Maybe<&2, String>, Bool, xx => is_wrong(xx),
          Some{why}, None{}, sound)))

# its inputs' records have no two fields of one name
law inputs_proper:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  {Declared.proper.all(inputs) == True{} : Bool}

def inputs_proper(path, inputs, answer, sound):
  all_hold(Declared.checks(path, inputs, answer), 7n,
    Fine.listed(path, inputs, answer, sound))

# nor has its answer
law answer_proper:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  {Shapes.proper(answer) == True{} : Bool}

def answer_proper(path, inputs, answer, sound):
  all_hold(Declared.checks(path, inputs, answer), 8n,
    Fine.listed(path, inputs, answer, sound))

# each of its path inputs is in the path
law slots_there:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  {Declared.within(I.names(I.Path{}, inputs),
    Declared.slots(String.split(path, '/'))) == True{} : Bool}

def slots_there(path, inputs, answer, sound):
  all_hold(Declared.checks(path, inputs, answer), 1n,
    Fine.listed(path, inputs, answer, sound))
