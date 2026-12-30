# What follows from a flag that was put together.
import Base

# True is not False
law absurd:
  for hh: {True{} == False{} : Bool}
  Empty

def absurd(hh):
  %hh : Bool.pick(Type, _, Unit, Empty)
  Unit{}

# False is not True
law impossible:
  for hh: {False{} == True{} : Bool}
  Empty

def impossible(hh):
  %hh : Bool.pick(Type, _, Empty, Unit)
  Unit{}

# the first of two that both hold
law left:
  for aa: Bool
  for bb: Bool
  for hh: {Bool.and(aa, bb) == True{} : Bool}
  {aa == True{} : Bool}

def left(aa, bb, hh):
  match aa bb:
    case True{} _:
      {==}
    case False{} _:
      Empty.absurd({False{} == True{} : Bool}, impossible(hh))

# the second of two that both hold
law right:
  for aa: Bool
  for bb: Bool
  for hh: {Bool.and(aa, bb) == True{} : Bool}
  {bb == True{} : Bool}

def right(aa, bb, hh):
  match aa bb:
    case True{} True{}:
      {==}
    case True{} False{}:
      Empty.absurd({False{} == True{} : Bool}, impossible(hh))
    case False{} bb:
      Empty.absurd({bb == True{} : Bool}, impossible(hh))

# the first of two of which neither holds
law neither_left:
  for aa: Bool
  for bb: Bool
  for hh: {Bool.or(aa, bb) == False{} : Bool}
  {aa == False{} : Bool}

def neither_left(aa, bb, hh):
  match aa bb:
    case False{} _:
      {==}
    case True{} _:
      Empty.absurd({True{} == False{} : Bool}, absurd(hh))

# the second of two of which neither holds
law neither_right:
  for aa: Bool
  for bb: Bool
  for hh: {Bool.or(aa, bb) == False{} : Bool}
  {bb == False{} : Bool}

def neither_right(aa, bb, hh):
  match aa bb:
    case False{} False{}:
      {==}
    case False{} True{}:
      Empty.absurd({True{} == False{} : Bool}, absurd(hh))
    case True{} bb:
      Empty.absurd({bb == False{} : Bool}, absurd(hh))

# what doesn't hold when its opposite does
law not_true:
  for aa: Bool
  for hh: {Bool.not(aa) == True{} : Bool}
  {aa == False{} : Bool}

def not_true(aa, hh):
  match aa:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, impossible(hh))
