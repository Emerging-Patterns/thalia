# proofs of laws/OtherRequestsGoOn.bend
import Base
import ezhttp@0.48.0.0/src/http.bend as Http
import ezhttp@0.48.0.0/src/qs.bend as Qs
import ../laws/OtherRequestsGoOn.bend as Laws
import ../main.bend as Docs

# when the page isn't asked for, what answers is asked
law goes_on:
  for shown: Unit -> Http.Reply
  for answer: Unit -> IO(Http.Reply)
  for +here: Bool
  for +so: {here == False{} : Bool}
  {Docs.answered(here, shown, answer) == answer(Unit{}) : IO(Http.Reply)}

def goes_on(shown, answer, here, so):
  %Equal.sym(Bool, here, False{}, so) :
    {Docs.answered(_, shown, answer) == answer(Unit{}) : IO(Http.Reply)}
  {==}

# a method that is neither GET nor HEAD doesn't ask for the page
law no_read:
  for +method: String
  for +there: Bool
  for +not_get: {String.eq(method, "GET") == False{} : Bool}
  for +not_head: {String.eq(method, "HEAD") == False{} : Bool}
  {Bool.and(Docs.reads(method), there) == False{} : Bool}

def no_read(method, there, not_get, not_head):
  %Equal.sym(Bool, String.eq(method, "GET"), False{}, not_get) :
    {Bool.and(Bool.or(_, String.eq(method, "HEAD")), there) == False{} : Bool}
  %Equal.sym(Bool, String.eq(method, "HEAD"), False{}, not_head) :
    {Bool.and(Bool.or(False{}, _), there) == False{} : Bool}
  {==}

# nothing and False is False
law and_false:
  for +one: Bool
  {Bool.and(one, False{}) == False{} : Bool}

def and_false(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# nor does another path
law not_here:
  for +method: String
  for +same: Bool
  for +so: {same == False{} : Bool}
  {Bool.and(Docs.reads(method), same) == False{} : Bool}

def not_here(method, same, so):
  %Equal.sym(Bool, same, False{}, so) :
    {Bool.and(Docs.reads(method), _) == False{} : Bool}
  and_false(Docs.reads(method))

def Laws.other_methods_go_on(path, shown, method, target, _headers, _sent, answer, not_get, not_head):
  goes_on(shown, answer,
    Bool.and(Docs.reads(method), String.eq(Qs.target.path(target), path)),
    no_read(method, String.eq(Qs.target.path(target), path), not_get, not_head))

def Laws.other_paths_go_on(path, shown, method, target, _headers, _sent, answer, other):
  goes_on(shown, answer,
    Bool.and(Docs.reads(method), String.eq(Qs.target.path(target), path)),
    not_here(method, String.eq(Qs.target.path(target), path), other))

def Laws.unread_goes_on(_path, shown, _why, answer):
  goes_on(shown, answer, False{}, {==})
