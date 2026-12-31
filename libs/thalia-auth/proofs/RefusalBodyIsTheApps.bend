# proofs of laws/RefusalBodyIsTheApps.bend
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ezjson@1.15.0.0/main.bend as Json
import ../laws/RefusalBodyIsTheApps.bend as Laws
import ../main.bend as Auth
import ../src/openapi.bend as Openapi

def Laws.bearer_default(open, is_good):
  {==}

def Laws.bearer_for_default(asked, open, pages, is_good):
  {==}

def Laws.documented_default(open):
  {==}

def Laws.documented_for_default(asked, open):
  {==}

def Laws.same_head(text, how):
  {==}

def Laws.none_refused(body, open, is_good, asked, answer, closed, none):
  %Equal.sym(Bool, Auth.opened(open, asked), False{}, closed) :
    {Auth.answered(Json.print(body), _, Auth.token(asked), is_good, answer)
      == IO.pure(Http.Reply, Auth.refused_with(Json.print(body), "Bearer"))
      : IO(Http.Reply)}
  %Equal.sym(Maybe<&2, String>, Auth.token(asked), None{}, none) :
    {Auth.answered(Json.print(body), False{}, _, is_good, answer)
      == IO.pure(Http.Reply, Auth.refused_with(Json.print(body), "Bearer"))
      : IO(Http.Reply)}
  {==}

def Laws.token_judged(body, open, is_good, asked, answer, token, closed, shown):
  %Equal.sym(Bool, Auth.opened(open, asked), False{}, closed) :
    {Auth.answered(Json.print(body), _, Auth.token(asked), is_good, answer)
      == IO.bind(Bool, Http.Reply, is_good(token),
        good => Auth.judged(Json.print(body), good, answer)) : IO(Http.Reply)}
  %Equal.sym(Maybe<&2, String>, Auth.token(asked), Some{token}, shown) :
    {Auth.answered(Json.print(body), False{}, _, is_good, answer)
      == IO.bind(Bool, Http.Reply, is_good(token),
        good => Auth.judged(Json.print(body), good, answer)) : IO(Http.Reply)}
  {==}

def Laws.bad_refused(text, answer):
  {==}

def Laws.none_refused_for(
  body,
  asked,
  open,
  pages,
  is_good,
  request,
  answer,
  closed,
  none
):
  %Equal.sym(Bool, Auth.free(asked, open, pages, request), False{}, closed) :
    {Auth.answered(Json.print(body), _, Auth.token(request), is_good, answer)
      == IO.pure(Http.Reply, Auth.refused_with(Json.print(body), "Bearer"))
      : IO(Http.Reply)}
  %Equal.sym(Maybe<&2, String>, Auth.token(request), None{}, none) :
    {Auth.answered(Json.print(body), False{}, _, is_good, answer)
      == IO.pure(Http.Reply, Auth.refused_with(Json.print(body), "Bearer"))
      : IO(Http.Reply)}
  {==}

def Laws.document_told(body, open, asked, answer, wanted):
  %Equal.sym(Bool, Auth.for_document(asked), True{}, wanted) :
    {Auth.told(_,
        members => Openapi.paths(Openapi.schema_of(body), open, members), answer)
      == IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
        reply => IO.pure(Http.Reply, Openapi.shown(
          members => Openapi.paths(Openapi.schema_of(body), open, members),
          reply))) : IO(Http.Reply)}
  {==}

def Laws.document_told_for(body, asked, open, request, answer, wanted):
  %Equal.sym(Bool, Auth.for_document(request), True{}, wanted) :
    {Auth.told(_, members => Openapi.by_route(Openapi.schema_of(body), asked,
        open, members), answer)
      == IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
        reply => IO.pure(Http.Reply, Openapi.shown(
          members => Openapi.by_route(Openapi.schema_of(body), asked, open,
            members), reply))) : IO(Http.Reply)}
  {==}

def Laws.added_shape(shape):
  {==}
