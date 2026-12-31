# proofs of laws/RepliesVaryByOrigin.bend
import Base
import ezhttp@0.62.0.0/src/cors.bend as Rules
import ezhttp@0.62.0.0/src/http.bend as Http
import ../laws/RepliesVaryByOrigin.bend as Laws
import ../laws/defs/Owned.bend as Owned
import ./lemmas/Owned.bend as POwned
import ../main.bend as Cors

# headers that the rules put a `Vary: Origin` in have one
law vary_there:
  for +hs: List<&2, Http.Header>
  for +acao: String
  for +credentials: Bool
  for +had: List<&2, Http.Header>
  {Laws.varies.in(List.append(&2, Http.Header,
    Rules.cors.cred_on(Rules.cors.vary_on(hs, acao, True{}), credentials), had))
    == True{} : Bool}

def vary_there(_hs, _acao, credentials, _had):
  match credentials:
    case False{}:
      {==}
    case True{}:
      {==}

# the same as shared_vary, of whatever origin the rules give
law given_vary:
  for +acao: String
  for +credentials: Bool
  for +expose: List<&2, String>
  for +reply: Http.Reply
  for +shared: {String.eq(acao, "*") == False{} : Bool}
  {Laws.varies(Cors.varied.on(String.is_empty(acao),
    Rules.cors.simple.add(reply, acao, credentials, expose,
      Bool.not(String.is_empty(acao))))) == True{} : Bool}

def given_vary(acao, credentials, expose, reply, shared):
  match acao:
    case SNil{}:
      match reply:
        case Http.Torn{_}:
          {==}
        case Http.Reply{_, _, _}:
          {==}
    case SCon{+ch, +more}:
      match reply:
        case Http.Torn{_}:
          {==}
        case Http.Reply{_, +had, _}:
          %Equal.sym(Bool, String.eq(SCon{ch, more}, "*"), False{}, shared) :
            {Laws.varies.in(List.append(&2, Http.Header, Rules.cors.cred_on(
              Rules.cors.vary_on(Rules.cors.expose_on(
                [Http.H{"Access-Control-Allow-Origin", SCon{ch, more}}], expose),
                SCon{ch, more}, Bool.and(Bool.not(_), True{})), credentials),
              had)) == True{} : Bool}
          vary_there(Rules.cors.expose_on(
            [Http.H{"Access-Control-Allow-Origin", SCon{ch, more}}], expose),
            SCon{ch, more}, credentials, had)

def Laws.shared_vary(
  origins,
  _methods,
  _allowed,
  credentials,
  _max_age,
  expose,
  _verb,
  _target,
  headers,
  _sent,
  reply,
  shared
):
  +sent = {Bool.and(credentials, Bool.not(Rules.cors.star(origins))) : Bool}
  given_vary(
    Rules.cors.acao(origins, sent, Http.headers.find(headers, "origin")),
    sent, expose, Cors.bare(reply), shared)

def Laws.refused_only_vary(
  origins,
  _methods,
  _allowed,
  credentials,
  _max_age,
  expose,
  _verb,
  _target,
  headers,
  _sent,
  status,
  had,
  body,
  none
):
  +credited = {Bool.and(credentials, Bool.not(Rules.cors.star(origins))) : Bool}
  +acao = Rules.cors.acao(origins, credited,
    Http.headers.find(headers, "origin"))
  %POwned.same_others(had) :
    {Cors.varied.on(String.is_empty(acao), Rules.cors.simple.add(
        Http.Reply{status, Cors.unowned(had), body}, acao, credited, expose,
        Bool.not(String.is_empty(acao))))
      == Http.Reply{status, Http.H{"Vary", "Origin"} <> _, body} : Http.Reply}
  %Equal.sym(Bool, String.is_empty(acao), True{}, none) :
    {Cors.varied.on(_, Rules.cors.simple.add(
        Http.Reply{status, Cors.unowned(had), body}, acao, credited, expose,
        Bool.not(_)))
      == Http.Reply{status, Http.H{"Vary", "Origin"} <> Cors.unowned(had), body}
      : Http.Reply}
  {==}
