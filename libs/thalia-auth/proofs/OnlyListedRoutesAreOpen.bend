# proofs of laws/OnlyListedRoutesAreOpen.bend
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ../laws/OnlyListedRoutesAreOpen.bend as Laws
import ../main.bend as Auth
import ../src/openapi.bend as Openapi

def Laws.unlisted_route_closed(
  asked,
  open,
  pages,
  is_good,
  method,
  target,
  headers,
  body,
  answer,
  id,
  rest,
  said,
  unlisted
):
  %Equal.sym(List<&2, Maybe<&2, String>>, asked([(method, target)]),
    Some{id} <> rest, said) :
    {Auth.answered(Auth.default_text(), Auth.free.by(_, open, pages, method, Qs.target.path(target)),
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      == Auth.answered(Auth.default_text(), False{},
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      : IO(Http.Reply)}
  %Equal.sym(Bool, Openapi.listed(open, Some{id}), False{}, unlisted) :
    {Auth.answered(Auth.default_text(), _,
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      == Auth.answered(Auth.default_text(), False{},
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      : IO(Http.Reply)}
  {==}

def Laws.no_page_closed(
  asked,
  open,
  pages,
  is_good,
  method,
  target,
  headers,
  body,
  answer,
  rest,
  said,
  no_page
):
  %Equal.sym(List<&2, Maybe<&2, String>>, asked([(method, target)]),
    None{} <> rest, said) :
    {Auth.answered(Auth.default_text(), Auth.free.by(_, open, pages, method, Qs.target.path(target)),
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      == Auth.answered(Auth.default_text(), False{},
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      : IO(Http.Reply)}
  %Equal.sym(Bool, Auth.paged(pages, method, Qs.target.path(target)), False{},
    no_page) :
    {Auth.answered(Auth.default_text(), _,
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      == Auth.answered(Auth.default_text(), False{},
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      : IO(Http.Reply)}
  {==}

def Laws.unsaid_closed(
  asked,
  open,
  pages,
  is_good,
  method,
  target,
  headers,
  body,
  answer,
  said
):
  %Equal.sym(List<&2, Maybe<&2, String>>, asked([(method, target)]), Nil{},
    said) :
    {Auth.answered(Auth.default_text(), Auth.free.by(_, open, pages, method, Qs.target.path(target)),
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      == Auth.answered(Auth.default_text(), False{},
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      : IO(Http.Reply)}
  {==}

def Laws.listed_route_open(
  asked,
  open,
  pages,
  is_good,
  method,
  target,
  headers,
  body,
  answer,
  id,
  rest,
  said,
  listed
):
  %Equal.sym(List<&2, Maybe<&2, String>>, asked([(method, target)]),
    Some{id} <> rest, said) :
    {Auth.answered(Auth.default_text(), Auth.free.by(_, open, pages, method, Qs.target.path(target)),
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      == answer(Unit{}) : IO(Http.Reply)}
  %Equal.sym(Bool, Openapi.listed(open, Some{id}), True{}, listed) :
    {Auth.answered(Auth.default_text(), _,
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      == answer(Unit{}) : IO(Http.Reply)}
  {==}

def Laws.page_open(
  asked,
  open,
  pages,
  is_good,
  method,
  target,
  headers,
  body,
  answer,
  rest,
  said,
  page
):
  %Equal.sym(List<&2, Maybe<&2, String>>, asked([(method, target)]),
    None{} <> rest, said) :
    {Auth.answered(Auth.default_text(), Auth.free.by(_, open, pages, method, Qs.target.path(target)),
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      == answer(Unit{}) : IO(Http.Reply)}
  %Equal.sym(Bool, Auth.paged(pages, method, Qs.target.path(target)), True{},
    page) :
    {Auth.answered(Auth.default_text(), _,
        Auth.token(Http.Request{method, target, headers, body}), is_good, answer)
      == answer(Unit{}) : IO(Http.Reply)}
  {==}

def Laws.closed_refused(is_good, answer):
  {==}

def Laws.closed_judged(token, is_good, answer):
  {==}

# nothing and-ed with False is True
law and_false:
  for aa: Bool
  {Bool.and(aa, False{}) == False{} : Bool}

def and_false(aa):
  match aa:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.other_id_unlisted(open, id, other):
  %Equal.sym(Bool, Openapi.among(id, open), False{}, other) :
    {Bool.and(Bool.not(String.is_empty(id)), _) == False{} : Bool}
  and_false(Bool.not(String.is_empty(id)))

def Laws.blank_unlisted(open):
  {==}

def Laws.only_reading(pages, method, path, no_get, no_head):
  %Equal.sym(Bool, String.eq(method, "GET"), False{}, no_get) :
    {Bool.and(Bool.or(_, String.eq(method, "HEAD")),
      Bool.and(Openapi.among(path, pages), String.starts_with(path, "/")))
      == False{} : Bool}
  %Equal.sym(Bool, String.eq(method, "HEAD"), False{}, no_head) :
    {Bool.and(Bool.or(False{}, _),
      Bool.and(Openapi.among(path, pages), String.starts_with(path, "/")))
      == False{} : Bool}
  {==}

def Laws.unlisted_page(pages, method, path, unlisted):
  %Equal.sym(Bool, Openapi.among(path, pages), False{}, unlisted) :
    {Bool.and(Bool.or(String.eq(method, "GET"), String.eq(method, "HEAD")),
      Bool.and(_, String.starts_with(path, "/"))) == False{} : Bool}
  and_false(Bool.or(String.eq(method, "GET"), String.eq(method, "HEAD")))
