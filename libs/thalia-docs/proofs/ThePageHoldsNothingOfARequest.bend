# proofs of laws/ThePageHoldsNothingOfARequest.bend
import Base
import ezhttp@0.50.0.0/src/http.bend as Http
import ezhttp@0.50.0.0/src/qs.bend as Qs
import ../laws/ThePageHoldsNothingOfARequest.bend as Laws
import ../main.bend as Docs

# when the page is asked for, what is shown is answered
law shows:
  for shown: Unit -> Http.Reply
  for answer: Unit -> IO(Http.Reply)
  for +here: Bool
  for +so: {here == True{} : Bool}
  {Docs.answered(here, shown, answer) == IO.pure(Http.Reply, shown(Unit{}))
    : IO(Http.Reply)}

def shows(shown, answer, here, so):
  %Equal.sym(Bool, here, True{}, so) :
    {Docs.answered(_, shown, answer) == IO.pure(Http.Reply, shown(Unit{}))
      : IO(Http.Reply)}
  {==}

def Laws.a_get_gets_the_page(path, shown, target, _headers, _sent, answer, here):
  shows(shown, answer, String.eq(Qs.target.path(target), path), here)

def Laws.a_head_gets_the_page(path, shown, target, _headers, _sent, answer, here):
  shows(shown, answer, String.eq(Qs.target.path(target), path), here)
