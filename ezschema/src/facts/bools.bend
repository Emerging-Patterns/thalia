# What follows from a flag that was put together.
import Base

# True is not False
law absurd:
  for hh: {True{} == False{} : Bool}
  Empty

# by rewriting one side into the other
def absurd(hh):
  %hh : Bool.pick(Type, _, Unit, Empty)
  Unit{}

# False is not True
law impossible:
  for hh: {False{} == True{} : Bool}
  Empty

# by rewriting one side into the other
def impossible(hh):
  %hh : Bool.pick(Type, _, Empty, Unit)
  Unit{}

# two that hold both do
law both:
  for aa: Bool
  for -bb: Bool
  for h1: {aa == True{} : Bool}
  for h2: {bb == True{} : Bool}
  {Bool.and(aa, bb) == True{} : Bool}

# by the cases of aa
def both(aa, bb, h1, h2):
  match aa:
    case True{}:
      h2
    case False{}:
      h1

# the first of two that both hold
law left:
  for aa: Bool
  for -bb: Bool
  for hh: {Bool.and(aa, bb) == True{} : Bool}
  {aa == True{} : Bool}

# by the cases of aa, with impossible
def left(aa, bb, hh):
  match aa:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, impossible(hh))

# the second of two that both hold
law right:
  for aa: Bool
  for -bb: Bool
  for hh: {Bool.and(aa, bb) == True{} : Bool}
  {bb == True{} : Bool}

# by the cases of aa, with impossible
def right(aa, bb, hh):
  match aa:
    case True{}:
      hh
    case False{}:
      Empty.absurd({bb == True{} : Bool}, impossible(hh))

# the first of two of which neither holds
law neither_left:
  for aa: Bool
  for -bb: Bool
  for hh: {Bool.or(aa, bb) == False{} : Bool}
  {aa == False{} : Bool}

# by the cases of aa, with absurd
def neither_left(aa, bb, hh):
  match aa:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, absurd(hh))

# the second of two of which neither holds
law neither_right:
  for aa: Bool
  for -bb: Bool
  for hh: {Bool.or(aa, bb) == False{} : Bool}
  {bb == False{} : Bool}

# by the cases of aa, with absurd
def neither_right(aa, bb, hh):
  match aa:
    case False{}:
      hh
    case True{}:
      Empty.absurd({bb == False{} : Bool}, absurd(hh))

# what doesn't hold when its opposite does
law not_true:
  for aa: Bool
  for hh: {Bool.not(aa) == True{} : Bool}
  {aa == False{} : Bool}

# by the cases of aa, with impossible
def not_true(aa, hh):
  match aa:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, impossible(hh))

# one of two holds when the first does
law or_left:
  for aa: Bool
  for -bb: Bool
  for hh: {aa == True{} : Bool}
  {Bool.or(aa, bb) == True{} : Bool}

# by the cases of aa, with impossible
def or_left(aa, bb, hh):
  match aa:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({bb == True{} : Bool}, impossible(hh))

# and when the second does
law or_right:
  for aa: Bool
  for -bb: Bool
  for hh: {bb == True{} : Bool}
  {Bool.or(aa, bb) == True{} : Bool}

# by the cases of aa
def or_right(aa, bb, hh):
  match aa:
    case True{}:
      {==}
    case False{}:
      hh
