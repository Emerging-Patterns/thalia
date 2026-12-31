# proofs of laws/OneOfEachHeader.bend
import Base
import ezhttp@0.57.0.0/src/cors.bend as Rules
import ezhttp@0.57.0.0/src/http.bend as Http
import ../laws/OneOfEachHeader.bend as Laws
import ../laws/OwnRepliesCarryTheRules.bend as Own
import ../laws/defs/Owned.bend as Owned
import ./OwnRepliesCarryTheRules.bend as POwn
import ./lemmas/Owned.bend as POwned
import ../main.bend as Cors

# nothing after nothing
law nil_then:
  for +hs: List<&2, Http.Header>
  for +rest: List<&2, Http.Header>
  {List.append(&2, Http.Header, hs, rest)
    == List.append(&2, Http.Header, List.append(&2, Http.Header, hs, []), rest)
    : List<&2, Http.Header>}

def nil_then(hs, rest):
  match hs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %nil_then(t, rest) :
        {h <> List.append(&2, Http.Header, t, rest) == h <> _
          : List<&2, Http.Header>}
      {==}

# whatever origin the rules give, a reply's own headers follow theirs
law follow:
  for +acao: String
  for +credentials: Bool
  for +expose: List<&2, String>
  for +status: U32
  for +rest: List<&2, Http.Header>
  for +body: String
  {Cors.varied.on(String.is_empty(acao), Rules.cors.simple.add(
      Http.Reply{status, rest, body}, acao, credentials, expose,
      Bool.not(String.is_empty(acao))))
    == Laws.followed(Cors.varied.on(String.is_empty(acao),
      Rules.cors.simple.add(Http.Reply{status, [], body}, acao, credentials,
        expose, Bool.not(String.is_empty(acao)))), rest)
    : Http.Reply}

def follow(acao, credentials, expose, status, rest, body):
  match acao:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      +hs = Rules.cors.simple_hs(SCon{ch, more}, credentials, expose)
      %nil_then(hs, rest) :
        {Http.Reply{status, List.append(&2, Http.Header, hs, rest), body}
          == Http.Reply{status, _, body} : Http.Reply}
      {==}

def Laws.theirs_taken_off(cfg, _verb, _target, headers, _sent, status, had, body):
  match cfg:
    case Rules.Cfg{+origins, _, _, +credentials, _, +expose}:
      +credited = {Bool.and(credentials, Bool.not(Rules.cors.star(origins))) : Bool}
      +acao = Rules.cors.acao(origins, credited,
        Http.headers.find(headers, "origin"))
      %POwned.same_others(had) :
        {Cors.varied.on(String.is_empty(acao), Rules.cors.simple.add(
            Http.Reply{status, Cors.unowned(had), body}, acao, credited,
            expose, Bool.not(String.is_empty(acao))))
          == Laws.followed(Cors.varied.on(String.is_empty(acao),
            Rules.cors.simple.add(Http.Reply{status, [], body}, acao,
              credited, expose, Bool.not(String.is_empty(acao)))), _)
          : Http.Reply}
      follow(acao, credited, expose, status, Cors.unowned(had), body)

# the rules' headers name each once, however the origin is answered
law fields_once:
  for +acao: String
  for +credentials: Bool
  for +star: Bool
  for +expose: List<&2, String>
  for +none: Bool
  {Laws.once(List.append(&2, Http.Header, Own.credited(credentials,
    Own.vary_unless(star, Own.exposed(expose,
      [Http.H{"Access-Control-Allow-Origin", acao}], none))), []))
    == True{} : Bool}

def fields_once(_acao, credentials, star, _expose, none):
  match credentials:
    case False{}:
      match star:
        case True{}:
          match none:
            case True{}:
              {==}
            case False{}:
              {==}
        case False{}:
          match none:
            case True{}:
              {==}
            case False{}:
              {==}
    case True{}:
      match star:
        case True{}:
          match none:
            case True{}:
              {==}
            case False{}:
              {==}
        case False{}:
          match none:
            case True{}:
              {==}
            case False{}:
              {==}

# as does what a reply without headers gets for any origin the rules give
law given_once:
  for +acao: String
  for +credentials: Bool
  for +expose: List<&2, String>
  for +refused: Bool
  {Laws.once(List.append(&2, Http.Header, Own.fields(acao, credentials, expose,
    refused), [])) == True{} : Bool}

def given_once(acao, credentials, expose, refused):
  match refused:
    case True{}:
      {==}
    case False{}:
      fields_once(acao, credentials, String.eq(acao, "*"), expose,
        List.is_empty(&2, String, expose))

def Laws.own_once(cfg, _verb, _target, headers, _sent, status, body):
  match cfg:
    case Rules.Cfg{+origins, +methods, +allowed, +credentials, +max_age,
        +expose}:
      +credited = {Bool.and(credentials, Bool.not(Rules.cors.star(origins))) : Bool}
      +acao = Rules.cors.acao(origins, credited,
        Http.headers.find(headers, "origin"))
      %Equal.sym(Http.Reply,
        Cors.adorn(Rules.Cfg{origins, methods, allowed, credentials, max_age,
          expose})(headers)(Http.Reply{status, [], body}),
        Http.Reply{status, List.append(&2, Http.Header, Own.fields(acao,
          credited, expose, String.is_empty(acao)), []), body},
        Own.given(origins, methods, allowed, credentials, max_age, expose,
          headers, status, [], body)) :
        {Laws.each_once(_) == True{} : Bool}
      given_once(acao, credited, expose, String.is_empty(acao))
