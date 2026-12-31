# proofs of laws/OnlyGoodTokensGoOn.bend
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ../laws/OnlyGoodTokensGoOn.bend as Laws
import ../main.bend as Auth

def Laws.none_refused(open, is_good, asked, answer, closed, none):
  %Equal.sym(Bool, Auth.opened(open, asked), False{}, closed) :
    {Auth.answered(Auth.default_text(), _, Auth.token(asked), is_good, answer)
      == IO.pure(Http.Reply, Auth.refused("Bearer")) : IO(Http.Reply)}
  %Equal.sym(Maybe<&2, String>, Auth.token(asked), None{}, none) :
    {Auth.answered(Auth.default_text(), False{}, _, is_good, answer)
      == IO.pure(Http.Reply, Auth.refused("Bearer")) : IO(Http.Reply)}
  {==}

def Laws.token_judged(open, is_good, asked, answer, token, closed, shown):
  %Equal.sym(Bool, Auth.opened(open, asked), False{}, closed) :
    {Auth.answered(Auth.default_text(), _, Auth.token(asked), is_good, answer)
      == IO.bind(Bool, Http.Reply, is_good(token),
        good => Auth.judged(Auth.default_text(), good, answer)) : IO(Http.Reply)}
  %Equal.sym(Maybe<&2, String>, Auth.token(asked), Some{token}, shown) :
    {Auth.answered(Auth.default_text(), False{}, _, is_good, answer)
      == IO.bind(Bool, Http.Reply, is_good(token),
        good => Auth.judged(Auth.default_text(), good, answer)) : IO(Http.Reply)}
  {==}

def Laws.bad_refused(answer):
  {==}

def Laws.good_goes_on(answer):
  {==}

def Laws.open_goes_on(open, is_good, asked, answer, opened):
  %Equal.sym(Bool, Auth.opened(open, asked), True{}, opened) :
    {Auth.answered(Auth.default_text(), _, Auth.token(asked), is_good, answer) == answer(Unit{})
      : IO(Http.Reply)}
  {==}

def Laws.all_closed(asked):
  match asked:
    case Http.Bad{_}:
      {==}
    case Http.Request{_, _, _, _}:
      {==}
