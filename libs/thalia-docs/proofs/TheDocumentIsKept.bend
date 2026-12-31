# proofs of laws/TheDocumentIsKept.bend
import Base
import ezhttp@0.60.0.0/src/http.bend as Http
import ezhttp@0.60.0.0/src/qs.bend as Qs
import ../laws/TheDocumentIsKept.bend as Laws
import ../main.bend as Docs
import ./OtherRequestsGoOn.bend as GoesOn
import ./ThePageHoldsNothingOfARequest.bend as Shown

# a yes and a yes
law both:
  for +one: Bool
  for +so: {one == True{} : Bool}
  {Bool.and(one, True{}) == True{} : Bool}

def both(one, so):
  %Equal.sym(Bool, one, True{}, so) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

# a no before anything is a no
law neither:
  for +one: Bool
  for +two: Bool
  for +so: {one == False{} : Bool}
  {Bool.and(one, two) == False{} : Bool}

def neither(one, two, so):
  %Equal.sym(Bool, one, False{}, so) : {Bool.and(_, two) == False{} : Bool}
  {==}

# anything before a no is a no
law never:
  for +one: Bool
  for +two: Bool
  for +so: {two == False{} : Bool}
  {Bool.and(one, two) == False{} : Bool}

def never(one, two, so):
  %Equal.sym(Bool, two, False{}, so) : {Bool.and(one, _) == False{} : Bool}
  GoesOn.and_false(one)

def Laws.a_get_gets_the_document(headers, text, target, _asked, _sent, answer, here):
  Shown.shows(_u => Http.Reply{200, headers, text}, answer,
    Bool.and(String.eq(Qs.target.path(target), "/openapi.json"), True{}),
    both(String.eq(Qs.target.path(target), "/openapi.json"), here))

def Laws.a_head_gets_the_document(headers, text, target, _asked, _sent, answer, here):
  Shown.shows(_u => Http.Reply{200, headers, text}, answer,
    Bool.and(String.eq(Qs.target.path(target), "/openapi.json"), True{}),
    both(String.eq(Qs.target.path(target), "/openapi.json"), here))

def Laws.other_methods_reach_the_app(made, method, target, _asked, _sent, answer, not_get, not_head):
  GoesOn.goes_on(_u => made, answer,
    Bool.and(Bool.and(Docs.reads(method), String.eq(Qs.target.path(target), "/openapi.json")),
      Docs.whole(made)),
    neither(Bool.and(Docs.reads(method), String.eq(Qs.target.path(target), "/openapi.json")),
      Docs.whole(made),
      GoesOn.no_read(method, String.eq(Qs.target.path(target), "/openapi.json"), not_get, not_head)))

def Laws.other_paths_reach_the_app(made, method, target, _asked, _sent, answer, other):
  GoesOn.goes_on(_u => made, answer,
    Bool.and(Bool.and(Docs.reads(method), String.eq(Qs.target.path(target), "/openapi.json")),
      Docs.whole(made)),
    neither(Bool.and(Docs.reads(method), String.eq(Qs.target.path(target), "/openapi.json")),
      Docs.whole(made),
      GoesOn.not_here(method, String.eq(Qs.target.path(target), "/openapi.json"), other)))

def Laws.only_a_200_is_kept(status, headers, text, request, answer, not_ok):
  +made : Http.Reply = Http.Reply{status, headers, text}
  +here = Docs.wanted("/openapi.json", request)
  GoesOn.goes_on(_u => made, answer, Bool.and(here, U32.is_eq(status, 200)),
    never(here, U32.is_eq(status, 200), not_ok))

def Laws.a_torn_reply_is_not_kept(why, request, answer):
  +made : Http.Reply = Http.Torn{why}
  +here = Docs.wanted("/openapi.json", request)
  GoesOn.goes_on(_u => made, answer, Bool.and(here, False{}), GoesOn.and_false(here))

# the kept reply or the app's, when the two are one
law either_is_the_apps:
  for +made: Http.Reply
  for answer: Unit -> IO(Http.Reply)
  for +here: Bool
  for +same: {answer(Unit{}) == IO.pure(Http.Reply, made) : IO(Http.Reply)}
  {Docs.answered(here, _u => made, answer) == answer(Unit{}) : IO(Http.Reply)}

def either_is_the_apps(made, answer, here, same):
  match here:
    case True{}:
      Equal.sym(IO(Http.Reply), answer(Unit{}), IO.pure(Http.Reply, made), same)
    case False{}:
      {==}

def Laws.the_answer_is_the_apps(made, request, answer, same):
  either_is_the_apps(made, answer,
    Bool.and(Docs.wanted("/openapi.json", request), Docs.whole(made)), same)

def Laws.prepared_asks_for_the_document(_serve):
  {==}

def Laws.prepared_errors_asks_for_the_document(_serve):
  {==}
