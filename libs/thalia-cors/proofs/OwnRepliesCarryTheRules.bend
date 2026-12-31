# proofs of laws/OwnRepliesCarryTheRules.bend
import Base
import ezhttp@0.61.0.0/src/cors.bend as Rules
import ezhttp@0.61.0.0/src/http.bend as Http
import ../laws/OwnRepliesCarryTheRules.bend as Laws
import ../laws/RepliesVaryByOrigin.bend as Vary
import ../main.bend as Cors
import ./RepliesVaryByOrigin.bend as PVary
import ../laws/defs/Owned.bend as Owned
import ./lemmas/Owned.bend as POwned
import ./lemmas/Opened.bend as Opened

# the rules' exposed headers are the law's
law exposed_as:
  for +hs: List<&2, Http.Header>
  for +expose: List<&2, String>
  for +none: Bool
  {Rules.cors.expose_of(hs, expose, none) == Laws.exposed(expose, hs, none)
    : List<&2, Http.Header>}

def exposed_as(_hs, _expose, none):
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

# as are its `Vary` and credentials, of an origin that is or isn't `*`
law credited_as:
  for +hs: List<&2, Http.Header>
  for +acao: String
  for +star: Bool
  for +credentials: Bool
  {Rules.cors.cred_on(Rules.cors.vary_on(hs, acao,
    Bool.and(Bool.not(star), True{})), credentials)
    == Laws.credited(credentials, Laws.vary_unless(star, hs))
    : List<&2, Http.Header>}

def credited_as(_hs, _acao, star, credentials):
  match star:
    case True{}:
      match credentials:
        case False{}:
          {==}
        case True{}:
          {==}
    case False{}:
      match credentials:
        case False{}:
          {==}
        case True{}:
          {==}

# a reply gets the law's headers, whatever origin the rules give
law fields_of:
  for +acao: String
  for +credentials: Bool
  for +expose: List<&2, String>
  for +status: U32
  for +had: List<&2, Http.Header>
  for +body: String
  {Cors.varied.on(String.is_empty(acao), Rules.cors.simple.add(
      Http.Reply{status, had, body}, acao, credentials, expose,
      Bool.not(String.is_empty(acao))))
    == Http.Reply{status, List.append(&2, Http.Header, Laws.fields(acao,
      credentials, expose, String.is_empty(acao)), had), body}
    : Http.Reply}

def fields_of(acao, credentials, expose, status, had, body):
  match acao:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      +acao = {SCon{ch, more} : String}
      +hs = {[Http.H{"Access-Control-Allow-Origin", acao}]
        : List<&2, Http.Header>}
      +none = List.is_empty(&2, String, expose)
      %exposed_as(hs, expose, none) :
        {Http.Reply{status, List.append(&2, Http.Header,
            Rules.cors.simple_hs(acao, credentials, expose), had), body}
          == Http.Reply{status, List.append(&2, Http.Header,
            Laws.credited(credentials, Laws.vary_unless(String.eq(acao, "*"),
              _)), had), body}
          : Http.Reply}
      %credited_as(Rules.cors.expose_of(hs, expose, none), acao,
        String.eq(acao, "*"), credentials) :
        {Http.Reply{status, List.append(&2, Http.Header,
            Rules.cors.simple_hs(acao, credentials, expose), had), body}
          == Http.Reply{status, List.append(&2, Http.Header, _, had), body}
          : Http.Reply}
      {==}

# the origin the rules give a request without one: `*` when `any` may ask
def named(any: Bool) -> String:
  match any:
    case True{}:
      "*"
    case False{}:
      ""

# what the rules give no origin, by whether `*` is listed, `s`, and ""
law none_by:
  for +origins: List<&2, String>
  for +credentials: Bool
  for +s: Bool
  for +hit: Bool
  for +star: {Rules.cors.star(origins) == s : Bool}
  {Rules.cors.acao.ok(origins, credentials, "", Bool.or(s, hit))
    == named(Bool.and(s, Bool.not(credentials))) : String}

def none_by(origins, credentials, s, hit, star):
  match credentials:
    case True{}:
      match s:
        case True{}:
          {==}
        case False{}:
          match hit:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}:
      match s:
        case True{}:
          %Equal.sym(Bool, Rules.cors.star(origins), True{}, star) :
            {Rules.cors.acao.star("", _) == "*" : String}
          {==}
        case False{}:
          match hit:
            case False{}:
              {==}
            case True{}:
              %Equal.sym(Bool, Rules.cors.star(origins), False{}, star) :
                {Rules.cors.acao.star("", _) == "" : String}
              {==}

# the headers of such a request are those of an unknown origin
law unknown_of:
  for +s: Bool
  for +credentials: Bool
  for +expose: List<&2, String>
  {Laws.fields(named(Bool.and(s, Bool.not(credentials))), credentials, expose,
      String.is_empty(named(Bool.and(s, Bool.not(credentials)))))
    == Laws.unknown(Bool.and(s, Bool.not(credentials)), expose)
    : List<&2, Http.Header>}

def unknown_of(s, credentials, _expose):
  match s:
    case False{}:
      {==}
    case True{}:
      match credentials:
        case True{}:
          {==}
        case False{}:
          {==}

def Laws.given(
  origins,
  _methods,
  _allowed,
  credentials,
  _max_age,
  expose,
  headers,
  status,
  had,
  body
):
  +credited = {Bool.and(credentials, Bool.not(Rules.cors.star(origins))) : Bool}
  +acao = Rules.cors.acao(origins, credited,
    Http.headers.find(headers, "origin"))
  %POwned.same_others(had) :
    {Cors.varied.on(String.is_empty(acao), Rules.cors.simple.add(
        Http.Reply{status, Cors.unowned(had), body}, acao, credited, expose,
        Bool.not(String.is_empty(acao))))
      == Http.Reply{status, List.append(&2, Http.Header, Laws.fields(acao,
        credited, expose, String.is_empty(acao)), _), body}
      : Http.Reply}
  fields_of(acao, credited, expose, status, Cors.unowned(had), body)

def Laws.no_origin(
  origins,
  methods,
  allowed,
  credentials,
  max_age,
  expose,
  headers,
  status,
  had,
  body,
  absent
):
  +s = Rules.cors.star(origins)
  +credited = {Bool.and(credentials, Bool.not(s)) : Bool}
  %Opened.anyone(s, credentials) :
    {Cors.adorn(
        Rules.Cfg{origins, methods, allowed, credentials, max_age, expose})(
        headers)(Http.Reply{status, had, body})
      == Http.Reply{status, List.append(&2, Http.Header, Laws.unknown(_,
        expose), Owned.others(had)), body} : Http.Reply}
  %unknown_of(s, credited, expose) :
    {Cors.adorn(
        Rules.Cfg{origins, methods, allowed, credentials, max_age, expose})(
        headers)(Http.Reply{status, had, body})
      == Http.Reply{status, List.append(&2, Http.Header, _, Owned.others(had)), body}
      : Http.Reply}
  %none_by(origins, credited, s, Rules.cors.hit("", origins), {==}) :
    {Cors.adorn(
        Rules.Cfg{origins, methods, allowed, credentials, max_age, expose})(
        headers)(Http.Reply{status, had, body})
      == Http.Reply{status, List.append(&2, Http.Header, Laws.fields(_,
        credited, expose, String.is_empty(_)),
        Owned.others(had)), body}
      : Http.Reply}
  %absent :
    {Cors.adorn(
        Rules.Cfg{origins, methods, allowed, credentials, max_age, expose})(
        headers)(Http.Reply{status, had, body})
      == Http.Reply{status, List.append(&2, Http.Header, Laws.fields(
        Rules.cors.acao(origins, credited, _), credited, expose,
        String.is_empty(Rules.cors.acao(origins, credited, _))),
        Owned.others(had)), body}
      : Http.Reply}
  Laws.given(origins, methods, allowed, credentials, max_age, expose, headers,
    status, had, body)

def Laws.own_vary(
  origins,
  methods,
  allowed,
  credentials,
  max_age,
  expose,
  headers,
  reply,
  shared
):
  Vary.shared_vary(origins, methods, allowed, credentials, max_age, expose, "",
    "", headers, "", reply, shared)

# a torn reply is left as it is, whatever is added and said to vary
law torn_left:
  for +why: String
  for +acao: String
  for +credentials: Bool
  for +expose: List<&2, String>
  for +varies: Bool
  for +add: Bool
  {Cors.varied.on(varies, Rules.cors.simple.add(Http.Torn{why}, acao,
    credentials, expose, add)) == Http.Torn{why} : Http.Reply}

def torn_left(_why, _acao, _credentials, _expose, varies, add):
  match varies:
    case True{}:
      match add:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      match add:
        case True{}:
          {==}
        case False{}:
          {==}

def Laws.torn_stays(cfg, headers, why):
  match cfg:
    case Rules.Cfg{+origins, _, _, +credentials, _, +expose}:
      +credited = {Bool.and(credentials, Bool.not(Rules.cors.star(origins))) : Bool}
      +acao = Rules.cors.acao(origins, credited,
        Http.headers.find(headers, "origin"))
      torn_left(why, acao, credited, expose, String.is_empty(acao),
        Bool.not(String.is_empty(acao)))
