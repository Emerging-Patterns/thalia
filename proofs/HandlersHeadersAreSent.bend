# The proofs of laws/HandlersHeadersAreSent.bend.
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x0dcd635e47a96b010e60ca265118e226/src/shape.bend as S
import 0x0dcd635e47a96b010e60ca265118e226/src/check.bend as Check
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/defs/values.bend as Values
import 0x0dcd635e47a96b010e60ca265118e226/src/declared.bend as Shapes
import ../laws/defs/Headers.bend as Defs
import 0x0dcd635e47a96b010e60ca265118e226/src/flat.bend as Flat
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/wrote.bend as Wrote
import ../laws/HandlersHeadersAreSent.bend as Laws
import ../laws/AnswersFitTheirShape.bend as Answers
import ./AnswersFitTheirShape.bend as Proved
import ../main.bend as T
import ../src/headers.bend as Headers
import ../src/route.bend as R
import ../src/value.bend as V
import ../src/declared.bend as Declared
import ezhttp@0.62.0.0/src/safe.bend as Safe

# an `or` with nothing
law or_false:
  for +one: Bool
  {Bool.or(one, False{}) == one : Bool}

def or_false(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# the names that are taken are those listed
law owned:
  for +name: String
  {Headers.owned(name) == Defs.among(name, Defs.owned()) : Bool}

# by the list
def owned(name):
  %Equal.sym(Bool, Bool.or(String.eq(name, "trailer"), False{}),
    String.eq(name, "trailer"), or_false(String.eq(name, "trailer"))) :
    {Headers.owned(name)
      == Bool.or(String.eq(name, "content-type"),
        Bool.or(String.eq(name, "content-length"),
        Bool.or(String.eq(name, "transfer-encoding"),
        Bool.or(String.eq(name, "connection"),
        Bool.or(String.eq(name, "keep-alive"),
        Bool.or(String.eq(name, "upgrade"),
        Bool.or(String.eq(name, "te"), _))))))) : Bool}
  {==}

# the values without control characters are those of the statement
law clean:
  for +text: String
  {Headers.clean(text) == Defs.value(text) : Bool}

# by the characters
def clean(text):
  match text:
    case SNil{}:
      {==}
    case SCon{Chr{+cp}, +more}:
      Equal.cong(Bool, Bool, rest => Bool.and(Defs.shown(cp), rest),
        Headers.clean(more), Defs.value(more), clean(more))

# so one header may be sent exactly when the statement says
law fine:
  for +name: String
  for +text: String
  {Headers.fine(name, text) == Defs.may(name, text) : Bool}

# by `owned` and `clean`
def fine(name, text):
  %owned(String.to_lower(name)) :
    {Headers.fine(name, text) == Bool.and(Safe.token(name),
      Bool.and(Bool.not(_), Defs.value(text))) : Bool}
  %clean(text) :
    {Headers.fine(name, text) == Bool.and(Safe.token(name),
      Bool.and(Bool.not(Headers.owned(String.to_lower(name))), _)) : Bool}
  {==}

# and all of them
law sound:
  for +headers: List<&2, Defs.Field()>
  {Headers.sound(headers) == Defs.all(headers) : Bool}

# by the headers
def sound(headers):
  match headers:
    case Nil{}:
      {==}
    case Con{(+name, +text), +more}:
      %fine(name, text) :
        {Headers.sound((name, text) <> more)
          == Bool.and(_, Defs.all(more)) : Bool}
      %sound(more) :
        {Headers.sound((name, text) <> more)
          == Bool.and(Headers.fine(name, text), _) : Bool}
      {==}

# they are written as given
law written:
  for +headers: List<&2, Defs.Field()>
  {Headers.written(headers) == Defs.lines(headers) : List<&2, Http.Header>}

# by the headers
def written(headers):
  match headers:
    case Nil{}:
      {==}
    case Con{(+name, +text), +more}:
      Equal.cong(List<&2, Http.Header>, List<&2, Http.Header>,
        rest => Http.H{name, text} <> rest, Headers.written(more),
        Defs.lines(more), written(more))

# what the route writes of a reply of any kind, when the headers may be sent
law put:
  for +headers: List<&2, Defs.Field()>
  for +reply: Http.Reply
  {R.adorned(True{}, True{}, headers, reply) == Defs.adorned(reply, headers)
    : Http.Reply}

# by the reply
def put(headers, reply):
  match reply:
    case Http.Reply{+status, +own, +body}:
      %written(headers) :
        {R.adorned(True{}, True{}, headers, Http.Reply{status, own, body})
          == Http.Reply{status, List.append(&2, Http.Header, own, _), body}
          : Http.Reply}
      {==}
    case Http.Torn{why}:
      {==}

def Laws.given_sent(headers, status, body, may, one):
  %Equal.sym(Bool, Headers.sound(headers), True{},
    Equal.trans(Bool, Headers.sound(headers), Defs.all(headers), True{},
      sound(headers), may)) :
    {R.adorned(_, Declared.is_status(status), headers,
      R.reply(R.Said{status, body}))
      == Defs.adorned(R.reply(R.Said{status, body}), headers) : Http.Reply}
  %Equal.sym(Bool, Declared.is_status(status), True{}, one) :
    {R.adorned(True{}, _, headers, R.reply(R.Said{status, body}))
      == Defs.adorned(R.reply(R.Said{status, body}), headers) : Http.Reply}
  put(headers, R.reply(R.Said{status, body}))

def Laws.bad_refused(headers, status, body, bad):
  %Equal.sym(Bool, Headers.sound(headers), False{},
    Equal.trans(Bool, Headers.sound(headers), Defs.all(headers), False{},
      sound(headers), bad)) :
    {R.adorned(_, Declared.is_status(status), headers,
      R.reply(R.Said{status, body})) == Http.Reply{500,
      [Http.H{"content-type", "application/json"}],
      Json.print(R.detail(Json.str("A header of the answer can't be sent")))}
      : Http.Reply}
  {==}

# a reply whose status is none is left as it is
law kept:
  for +headers: List<&2, Defs.Field()>
  for +reply: Http.Reply
  {R.adorned(True{}, False{}, headers, reply) == reply : Http.Reply}

# by the reply
def kept(headers, reply):
  match reply:
    case Http.Reply{_, _, _}:
      {==}
    case Http.Torn{_}:
      {==}

def Laws.no_status_bare(headers, status, body, may, none):
  %Equal.sym(Bool, Headers.sound(headers), True{},
    Equal.trans(Bool, Headers.sound(headers), Defs.all(headers), True{},
      sound(headers), may)) :
    {R.adorned(_, Declared.is_status(status), headers,
      R.reply(R.Said{status, body})) == R.reply(R.Said{status, body})
      : Http.Reply}
  %Equal.sym(Bool, Declared.is_status(status), False{}, none) :
    {R.adorned(True{}, _, headers, R.reply(R.Said{status, body}))
      == R.reply(R.Said{status, body}) : Http.Reply}
  kept(headers, R.reply(R.Said{status, body}))

# of what sent_fits says, what is sent
law sent_of:
  for -A: Type
  for -B: Type
  for both: A & B
  A

# the first of the two
def sent_of(A, B, both):
  (one, _) = both
  one

# nothing after a list leaves it
law ending:
  for +headers: List<&2, Defs.Field()>
  {List.append(&2, Defs.Field(), headers, []) == headers
    : List<&2, Defs.Field()>}

# by the list
def ending(headers):
  match headers:
    case Nil{}:
      {==}
    case Con{+one, +more}:
      Equal.cong(List<&2, Defs.Field()>, List<&2, Defs.Field()>,
        rest => one <> rest, List.append(&2, Defs.Field(), more, []), more,
        ending(more))

# what is worn over what is worn is both, in order
law both:
  for +outer: List<&2, Defs.Field()>
  for +inner: List<&2, Defs.Field()>
  for +got: R.Said
  {T.worn(outer, T.worn(inner, got))
    == T.worn(List.append(&2, Defs.Field(), outer, inner), got) : R.Said}

# three lists in either grouping
law grouped:
  for +one: List<&2, Defs.Field()>
  for +two: List<&2, Defs.Field()>
  for +three: List<&2, Defs.Field()>
  {List.append(&2, Defs.Field(), one, List.append(&2, Defs.Field(), two, three))
    == List.append(&2, Defs.Field(),
      List.append(&2, Defs.Field(), one, two), three) : List<&2, Defs.Field()>}

# by the first
def grouped(one, two, three):
  match one:
    case Nil{}:
      {==}
    case Con{+first, +more}:
      Equal.cong(List<&2, Defs.Field()>, List<&2, Defs.Field()>,
        rest => first <> rest,
        List.append(&2, Defs.Field(), more,
          List.append(&2, Defs.Field(), two, three)),
        List.append(&2, Defs.Field(),
          List.append(&2, Defs.Field(), more, two), three),
        grouped(more, two, three))

# by the answer
def both(outer, inner, got):
  match got:
    case R.Said{_, _}:
      {==}
    case R.Refused{_, _}:
      {==}
    case R.Turned{+had, +code, +why}:
      Equal.cong(List<&2, Defs.Field()>, R.Said,
        headers => R.Turned{headers, code, why},
        List.append(&2, Defs.Field(), outer,
          List.append(&2, Defs.Field(), inner, had)),
        List.append(&2, Defs.Field(),
          List.append(&2, Defs.Field(), outer, inner), had),
        grouped(outer, inner, had))
    case R.Headed{+had, +code, +body}:
      Equal.cong(List<&2, Defs.Field()>, R.Said,
        headers => R.Headed{headers, code, body},
        List.append(&2, Defs.Field(), outer,
          List.append(&2, Defs.Field(), inner, had)),
        List.append(&2, Defs.Field(),
          List.append(&2, Defs.Field(), outer, inner), had),
        grouped(outer, inner, had))

def Laws.value_headed(headers, status, answer, value, values, proper, good, json):
  %ending(headers) :
    {T.worn(headers, T.settled(status, T.said(0, answer, T.Ok{value})))
      == R.Headed{_, status, S.json(answer, value)} : R.Said}
  Equal.cong(R.Said, R.Said,
    got => T.worn(headers, T.settled(status, got)),
    T.said(0, answer, T.Ok{value}), R.Said{0, S.json(answer, value)},
    sent_of({T.said(0, answer, T.Ok{value})
        == R.Said{0, S.json(answer, value)} : R.Said},
      {Values.fit(answer, values) == True{} : Bool},
      Answers.sent_fits(0, answer, value, values, proper, good, json)))

def Laws.refusal_headed(headers, status, _answer, refused, why):
  Equal.cong(List<&2, Defs.Field()>, R.Said,
    worn => R.Turned{worn, refused, Json.str(why)},
    List.append(&2, Defs.Field(), headers, []), headers, ending(headers))

def Laws.unfit_bare(headers, status, answer, value, errors, wrong, json):
  Equal.cong(R.Said, R.Said,
    got => T.worn(headers, T.settled(status, got)),
    T.said(0, answer, T.Ok{value}), R.Refused{500, Json.arr(errors)},
    Answers.unfit_refused(0, answer, value, errors, wrong, json))

def Laws.no_json_bare(_headers, status, answer, value, none):
  +sends = S.json(answer, value)
  %Equal.sym(Value.Json, Flat.json(answer, value), sends, Wrote.json_same(answer, value)) :
    {T.worn(_headers, T.settled(status, T.judged(V.fit(V.loose(answer), _), 0, answer, _)))
      == T.judged(V.fit(V.loose(answer), _), status, answer, _) : R.Said}
  %Equal.sym(Bool, V.fit(V.loose(answer), sends), False{}, none) :
    {T.worn(_headers, T.settled(status, T.judged(_, 0, answer, sends)))
      == T.judged(_, status, answer, sends) : R.Said}
  {==}

def Laws.outer_first(outer, inner, status, answer, reply):
  both(outer, inner, T.carried(status, answer, reply))

def Laws.then_keeps(_A, _B, _headers, _reply, _go):
  {==}
