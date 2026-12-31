# the little of `Bool` that whether cookies are allowed rests on
import Base

# nothing and no is no
law and_false:
  for +one: Bool
  {Bool.and(one, False{}) == False{} : Bool}

def and_false(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# without a star, what was asked for stays
law kept:
  for +credentials: Bool
  for +star: Bool
  for +plain: {star == False{} : Bool}
  {Bool.and(credentials, Bool.not(star)) == credentials : Bool}

def kept(credentials, star, plain):
  match credentials:
    case True{}:
      %Equal.sym(Bool, star, False{}, plain) : {Bool.not(_) == True{} : Bool}
      {==}
    case False{}:
      {==}

# who may ask anyone, with cookies allowed only without a star
law anyone:
  for +star: Bool
  for +credentials: Bool
  {Bool.and(star, Bool.not(Bool.and(credentials, Bool.not(star)))) == star
    : Bool}

def anyone(star, credentials):
  match star:
    case True{}:
      match credentials:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      {==}

# yes is not no
law impossible:
  for +same: {True{} == False{} : Bool}
  Empty

def impossible(same):
  %same : Bool.pick(Type, _, Unit, Empty)
  Unit{}
