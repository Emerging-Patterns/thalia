# proofs of laws/DocumentAsksByRoute.bend
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ezjson@1.15.0.0/src/value.bend as Value
import ../laws/DocumentAsksByRoute.bend as Laws
import ../laws/defs/Names.bend as Names
import ../main.bend as Auth
import ../src/openapi.bend as Openapi

def Laws.one_rule(open, pages, method, path, id, rest):
  {==}

def Laws.freed_listed(open, line, lines, id, ids, listed):
  %Equal.sym(Bool, Openapi.listed(open, id), True{}, listed) :
    {Openapi.kept(_, line, Openapi.freed(open, lines, ids))
      == line <> Openapi.freed(open, lines, ids) : List<&2, Openapi.Line()>}
  {==}

def Laws.freed_unlisted(open, line, lines, id, ids, unlisted):
  %Equal.sym(Bool, Openapi.listed(open, id), False{}, unlisted) :
    {Openapi.kept(_, line, Openapi.freed(open, lines, ids))
      == Openapi.freed(open, lines, ids) : List<&2, Openapi.Line()>}
  {==}

def Laws.freed_unsaid(open, lines):
  match lines:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def Laws.operation_asked(path, name, value, more, rest, method):
  %Equal.sym(Bool, Openapi.among(name, Openapi.methods()), True{}, method) :
    {Openapi.kept(_, (String.to_upper(name), path),
        Openapi.operations.of(path, more, rest))
      == (String.to_upper(name), path) <> Openapi.operations.of(path, more, rest)
      : List<&2, Openapi.Line()>}
  {==}

def Laws.path_asked(path, value, more):
  {==}

def Laws.closed_secured(shape, free, path, name, value, more, method, closed):
  %Equal.sym(Bool, Openapi.among(name, Openapi.methods()), True{}, method) :
    {(name, Openapi.method.at(shape, Bool.and(_,
        Bool.not(Openapi.among_lines(String.to_upper(name), path, free))),
        value)) <> Openapi.route.members(shape, free, path, more)
      == (name, Openapi.operation(shape, value))
        <> Openapi.route.members(shape, free, path, more) : List<&2, Value.Member()>}
  %Equal.sym(Bool, Openapi.among_lines(String.to_upper(name), path, free),
    False{}, closed) :
    {(name, Openapi.method.at(shape, Bool.not(_), value))
        <> Openapi.route.members(shape, free, path, more)
      == (name, Openapi.operation(shape, value))
        <> Openapi.route.members(shape, free, path, more) : List<&2, Value.Member()>}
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

def Laws.open_kept(shape, free, path, name, value, more, there):
  %Equal.sym(Bool, Openapi.among_lines(String.to_upper(name), path, free),
    True{}, there) :
    {(name, Openapi.method.at(shape, Bool.and(Openapi.among(name, Openapi.methods()),
        Bool.not(_)), value)) <> Openapi.route.members(shape, free, path, more)
      == (name, value) <> Openapi.route.members(shape, free, path, more)
      : List<&2, Value.Member()>}
  %Equal.sym(Bool, Bool.and(Openapi.among(name, Openapi.methods()), False{}),
    False{}, and_false(Openapi.among(name, Openapi.methods()))) :
    {(name, Openapi.method.at(shape, _, value))
        <> Openapi.route.members(shape, free, path, more)
      == (name, value) <> Openapi.route.members(shape, free, path, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.other_kept(shape, free, path, name, value, more, other):
  %Equal.sym(Bool, Openapi.among(name, Openapi.methods()), False{}, other) :
    {(name, Openapi.method.at(shape, Bool.and(_,
        Bool.not(Openapi.among_lines(String.to_upper(name), path, free))),
        value)) <> Openapi.route.members(shape, free, path, more)
      == (name, value) <> Openapi.route.members(shape, free, path, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.path_judged(shape, free, path, value, more):
  {==}

def Laws.item_judged(shape, free, path, pairs):
  {==}

def Laws.routes_stay(shape, free, members):
  match members:
    case Nil{}:
      {==}
    case Con{(+name, _), +more}:
      %Equal.sym(List<&2, String>, Names.of(Openapi.routes(shape, free, more)),
        Names.of(more), Laws.routes_stay(shape, free, more)) :
        {name <> _ == name <> Names.of(more) : List<&2, String>}
      {==}

def Laws.members_stay(shape, free, path, members):
  match members:
    case Nil{}:
      {==}
    case Con{(+name, _), +more}:
      %Equal.sym(List<&2, String>,
        Names.of(Openapi.route.members(shape, free, path, more)), Names.of(more),
        Laws.members_stay(shape, free, path, more)) :
        {name <> _ == name <> Names.of(more) : List<&2, String>}
      {==}

def Laws.by_asking(shape, asked, open, members):
  {==}

def Laws.document_by_route(asked, open, request, answer, wanted):
  %Equal.sym(Bool, Auth.for_document(request), True{}, wanted) :
    {Auth.told(_, members => Openapi.by_route(Openapi.refusal(), asked, open, members), answer)
      == IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
        reply => IO.pure(Http.Reply, Openapi.shown(
          members => Openapi.by_route(Openapi.refusal(), asked, open, members), reply)))
      : IO(Http.Reply)}
  {==}

def Laws.other_by_route(asked, open, request, answer, other):
  %Equal.sym(Bool, Auth.for_document(request), False{}, other) :
    {Auth.told(_, members => Openapi.by_route(Openapi.refusal(), asked, open, members), answer)
      == answer(Unit{}) : IO(Http.Reply)}
  {==}
