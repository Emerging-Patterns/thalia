# what the plugin takes off a reply is what the laws' `others` leaves out
import Base
import ezhttp@0.57.0.0/src/cors.bend as Rules
import ezhttp@0.57.0.0/src/http.bend as Http
import ../../laws/defs/Owned.bend as Owned
import ../../main.bend as Cors

# one header is kept or not by the same choice
law same_step:
  for +taken: Bool
  for +header: Http.Header
  for +rest: List<&2, Http.Header>
  {Cors.unowned.step(taken, header, rest) == Owned.unless(taken, header, rest)
    : List<&2, Http.Header>}

def same_step(taken, _header, _rest):
  match taken:
    case True{}:
      {==}
    case False{}:
      {==}

# so are all of them
law same_others:
  for +had: List<&2, Http.Header>
  {Cors.unowned(had) == Owned.others(had) : List<&2, Http.Header>}

def same_others(had):
  match had:
    case Nil{}:
      {==}
    case Con{Http.H{+name, +value}, +more}:
      %same_others(more) :
        {Cors.unowned(Con{Http.H{name, value}, more})
          == Owned.unless(Owned.mine(name), Http.H{name, value}, _)
          : List<&2, Http.Header>}
      same_step(Owned.mine(name), Http.H{name, value}, Cors.unowned(more))
