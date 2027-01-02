# proofs of laws/ErrorsTakeTheAppsShape.bend
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x0dcd635e47a96b010e60ca265118e226/src/shape.bend as S
import 0x0dcd635e47a96b010e60ca265118e226/src/object.bend as Object
import 0x0dcd635e47a96b010e60ca265118e226/src/json_schema.bend as J
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/cells.bend as Cells
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/objects.bend as Objects
import ../laws/ErrorsTakeTheAppsShape.bend as Laws
import ../laws/defs/Headers.bend as Defs
import ../laws/defs/Shaped.bend as Shaped
import ./HandlersHeadersAreSent.bend as Headed
import ../main.bend as T
import ../src/headers.bend as Headers
import ../src/route.bend as R
import ../src/document.bend as D
import ../src/declared.bend as Declared

# with no headers put on it, what is written stays as it is
law bare_written:
  for +bare: Bool
  for +one: Bool
  for +status: U32
  for +body: Value.Json
  {R.adorned(True{}, one, Nil{}, R.written(bare, one, status, body))
    == R.written(bare, one, status, body) : Http.Reply}

# by what is known of the status
def bare_written(bare, one, status, body):
  match bare one:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def Laws.written_as_before(_headers, _status, _reason):
  ({==}, {==})

# a refusal of thalia's is one with no header, whether its status is one or not
law none_put:
  for +one: Bool
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +status: U32
  for +reason: Value.Json
  {T.refusal(one, shape, told, Nil{}, status, reason)
    == T.refusal(Bool.and(one, True{}), shape, told, Nil{}, status, reason)
    : Http.Reply}

# by the status
def none_put(one, shape, told, status, reason):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.one_of_thalias(shape, told, status, reason):
  none_put(Declared.is_status(status), shape, told, status, reason)

# whatever is written as the body, the rest of the reply is the same, with a
# handler's headers too
law adorned_bare:
  for +sound: Bool
  for +one: Bool
  for +headers: List<&2, Defs.Field()>
  for +bare: Bool
  for +status: U32
  for +body: Value.Json
  for +other: Value.Json
  {Shaped.bare(R.adorned(sound, one, headers,
      R.written(bare, one, status, body)))
    == Shaped.bare(R.adorned(sound, one, headers,
      R.written(bare, one, status, other))) : Http.Reply}

# by what is known of the headers and the status
def adorned_bare(sound, one, headers, bare, status, body, other):
  match sound one bare:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

# so of a refusal that is put in the shape or not
law refusal_bare:
  for +sends: Bool
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +reason: Value.Json
  {Shaped.bare(T.refusal(sends, shape, told, headers, status, reason))
    == Shaped.bare(R.reply(R.Turned{headers, status, reason})) : Http.Reply}

# by whether it is
def refusal_bare(sends, shape, told, headers, status, reason):
  match sends:
    case True{}:
      adorned_bare(Headers.sound(headers), Declared.is_status(status), headers,
        Declared.bodiless(status), status,
        T.fitted(T.answered(status, shape, told(status, T.why(reason))),
          reason), R.detail(reason))
    case False{}:
      {==}

def Laws.only_the_body(shape, told, headers, status, reason):
  refusal_bare(Bool.and(Declared.is_status(status), Headers.sound(headers)),
    shape, told, headers, status, reason)

# the headers of a law's statement may be sent, or not
law sound_is:
  for +headers: List<&2, Defs.Field()>
  for +may: Bool
  for +known: {Defs.all(headers) == may : Bool}
  {Headers.sound(headers) == may : Bool}

# by the proof that the two agree
def sound_is(headers, may, known):
  Equal.trans(Bool, Headers.sound(headers), Defs.all(headers), may,
    Headed.sound(headers), known)

def Laws.told_body(shape, told, headers, status, reason, sends, one, may, fits):
  %Equal.sym(Bool, Declared.is_status(status), True{}, one) :
    {T.refusal(Bool.and(_, Headers.sound(headers)), shape, told, headers,
      status, reason)
      == R.reply(R.Headed{headers, status, sends}) : Http.Reply}
  %Equal.sym(Bool, Headers.sound(headers), True{},
    sound_is(headers, True{}, may)) :
    {T.refusal(_, shape, told, headers,
      status, reason)
      == R.reply(R.Headed{headers, status, sends}) : Http.Reply}
  %Equal.sym(R.Said,
    T.answered(status, shape, told(status, T.why(reason))),
    R.Said{status, sends}, fits) :
    {R.reply(R.Headed{headers, status, T.fitted(_, reason)})
      == R.reply(R.Headed{headers, status, sends}) : Http.Reply}
  {==}

def Laws.unfit_plain(shape, told, headers, status, reason, errors, one, may, unfit):
  %Equal.sym(Bool, Declared.is_status(status), True{}, one) :
    {T.refusal(Bool.and(_, Headers.sound(headers)), shape, told, headers,
      status, reason)
      == R.reply(R.Turned{headers, status, reason}) : Http.Reply}
  %Equal.sym(Bool, Headers.sound(headers), True{},
    sound_is(headers, True{}, may)) :
    {T.refusal(_, shape, told, headers,
      status, reason)
      == R.reply(R.Turned{headers, status, reason}) : Http.Reply}
  %Equal.sym(R.Said,
    T.answered(status, shape, told(status, T.why(reason))),
    R.Refused{500, errors}, unfit) :
    {R.reply(R.Headed{headers, status, T.fitted(_, reason)})
      == R.reply(R.Turned{headers, status, reason}) : Http.Reply}
  {==}

def Laws.no_status_plain(shape, told, headers, status, reason, none):
  %Equal.sym(Bool, Declared.is_status(status), False{}, none) :
    {T.refusal(Bool.and(_, Headers.sound(headers)), shape, told, headers,
      status, reason)
      == R.reply(R.Turned{headers, status, reason}) : Http.Reply}
  {==}

# nothing is put in the shape with a header that can't be sent
law unsound_plain:
  for +one: Bool
  for +shape: S.Shape
  for told: @+status: U32 -> @+why: T.Why -> S.Of(shape)
  for +headers: List<&2, Defs.Field()>
  for +status: U32
  for +reason: Value.Json
  {T.refusal(Bool.and(one, False{}), shape, told, headers, status, reason)
    == R.reply(R.Turned{headers, status, reason}) : Http.Reply}

# by the status
def unsound_plain(one, shape, told, headers, status, reason):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.bad_header_plain(shape, told, headers, status, reason, bad):
  %Equal.sym(Bool, Headers.sound(headers), False{},
    sound_is(headers, False{}, bad)) :
    {T.refusal(Bool.and(Declared.is_status(status), _), shape, told, headers,
      status, reason)
      == R.reply(R.Turned{headers, status, reason}) : Http.Reply}
  unsound_plain(Declared.is_status(status), shape, told, headers, status,
    reason)

def Laws.answers_untouched(_shape, _told, _headers, _status, _body):
  ({==}, {==})

def Laws.unrouted_written(_render, _query, _headers, _len, _words):
  {==}

def Laws.unallowed_written(
  _render,
  _verb,
  _more,
  _query,
  _headers,
  _len,
  _words
):
  {==}

def Laws.routed_written(
  _render,
  _run,
  _path,
  _query,
  _headers,
  _len,
  _words
):
  {==}

def Laws.served(
  _shape,
  _told,
  _plugins,
  _title,
  _version,
  _routes,
  _method,
  _target,
  _headers,
  _len,
  _words
):
  {==}

def Laws.wrong_said(_status, _answer, _refused, _problems):
  {==}

def Laws.wrong_headed(headers, _status, _answer, refused, problems):
  Equal.cong(List<&2, Defs.Field()>, R.Said,
    worn => R.Turned{worn, refused,
      Json.arr_of(~T.Problem, ~T.entry, problems)},
    List.append(&2, Defs.Field(), headers, []), headers,
    Headed.ending(headers))

def Laws.wrong_stops(_A, _B, _status, _problems, _go):
  {==}

def Laws.reason_given(_text):
  {==}

# a list turned twice is itself, before what it was turned onto
law turned_twice:
  for -A: Data
  for +xs: List<&2, A>
  for +acc: List<&2, A>
  for +out: List<&2, A>
  {List.reverse.go(&2, A, List.reverse.go(&2, A, xs, acc), out)
    == List.reverse.go(&2, A, acc, List.append(&2, A, xs, out))
    : List<&2, A>}

# by the list
def turned_twice(A, xs, acc, out):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +more}:
      turned_twice(A, more, x <> acc, out)

# nothing after a list leaves it
law ended:
  for -A: Data
  for +xs: List<&2, A>
  {List.append(&2, A, xs, []) == xs : List<&2, A>}

# by the list
def ended(A, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +more}:
      Equal.cong(List<&2, A>, List<&2, A>, rest => x <> rest,
        List.append(&2, A, more, []), more, ended(A, more))

# the two together
law back:
  for -A: Data
  for +xs: List<&2, A>
  {List.reverse(&2, A, List.reverse.go(&2, A, xs, [])) == xs : List<&2, A>}

# from both
def back(A, xs):
  Equal.trans(List<&2, A>,
    List.reverse(&2, A, List.reverse.go(&2, A, xs, [])),
    List.append(&2, A, xs, []), xs, turned_twice(A, xs, [], []), ended(A, xs))

# the cells of a way
def ways(loc: List<&2, String>) -> Value.Json:
  match loc:
    case Nil{}:
      Value.JNil{}
    case Con{name, more}:
      Value.JCons{Value.JStr{name}, ways(more)}

# ezjson turns a way around twice
law way_written:
  for +loc: List<&2, String>
  for +acc: Value.Json
  {Value.reverse(Value.arr_of.go(~String, ~Json.str, loc, acc), Value.JNil{})
    == Value.reverse(acc, ways(loc)) : Value.Json}

# by the way
def way_written(loc, acc):
  match loc:
    case Nil{}:
      {==}
    case Con{+name, +more}:
      way_written(more, Value.JCons{Value.JStr{name}, acc})

# and reads it back, the last first
law way_read:
  for +loc: List<&2, String>
  for +acc: List<&2, String>
  {Value.as_list.go(~String, ~T.part, ways(loc), Some{acc})
    == Some{List.reverse.go(&2, String, loc, acc)}
    : Maybe<&2, List<&2, String>>}

# by the way
def way_read(loc, acc):
  match loc:
    case Nil{}:
      {==}
    case Con{+name, +more}:
      way_read(more, name <> acc)

def Laws.written_entry(_kind, _loc, _msg):
  {==}

def Laws.read_off(kind, loc, msg, input):
  %Equal.sym(Value.Json,
    Value.reverse(Value.arr_of.go(~String, ~Json.str, loc, Value.JNil{}),
      Value.JNil{}), ways(loc), way_written(loc, Value.JNil{})) :
    {Some{T.Problem{kind, Maybe.default(&2, List<&2, String>,
      Value.as_list(~String, ~T.part, Value.JArr{_}), Nil{}), msg}}
      == Some{T.Problem{kind, loc, msg}} : Maybe<&2, T.Problem>}
  %Equal.sym(Maybe<&2, List<&2, String>>,
    Value.as_list.go(~String, ~T.part, ways(loc), Some{[]}),
    Some{List.reverse.go(&2, String, loc, [])}, way_read(loc, [])) :
    {Some{T.Problem{kind, Maybe.default(&2, List<&2, String>,
      Value.as_list.turn(String, _), Nil{}), msg}}
      == Some{T.Problem{kind, loc, msg}} : Maybe<&2, T.Problem>}
  Equal.cong(List<&2, String>, Maybe<&2, T.Problem>,
    way => Some{T.Problem{kind, way, msg}},
    List.reverse(&2, String, List.reverse.go(&2, String, loc, [])), loc,
    back(String, loc))

# the cells of an array of problems
def listed(problems: List<&2, T.Problem>) -> Value.Json:
  match problems:
    case Nil{}:
      Value.JNil{}
    case Con{one, more}:
      Value.JCons{T.entry(one), listed(more)}

# turned around twice too
law all_written:
  for +problems: List<&2, T.Problem>
  for +acc: Value.Json
  {Value.reverse(Value.arr_of.go(~T.Problem, ~T.entry, problems, acc),
    Value.JNil{}) == Value.reverse(acc, listed(problems)) : Value.Json}

# by the problems
def all_written(problems, acc):
  match problems:
    case Nil{}:
      {==}
    case Con{+one, +more}:
      all_written(more, Value.JCons{T.entry(one), acc})

# one is read back
law one_read:
  for +one: T.Problem
  {T.problem_of(T.entry(one)) == Some{one} : Maybe<&2, T.Problem>}

# as any of thalia's
def one_read(one):
  match one:
    case T.Problem{+kind, +loc, +msg}:
      Laws.read_off(kind, loc, msg, Value.JNull{})

# and so all of them, the last first
law all_read:
  for +problems: List<&2, T.Problem>
  for +acc: List<&2, T.Problem>
  {Value.as_list.go(~T.Problem, ~T.problem_of, listed(problems), Some{acc})
    == Some{List.reverse.go(&2, T.Problem, problems, acc)}
    : Maybe<&2, List<&2, T.Problem>>}

# by the problems
def all_read(problems, acc):
  match problems:
    case Nil{}:
      {==}
    case Con{+one, +more}:
      %Equal.sym(Maybe<&2, T.Problem>, T.problem_of(T.entry(one)), Some{one},
        one_read(one)) :
        {Value.as_list.go(~T.Problem, ~T.problem_of, listed(more),
          Value.as_list.add(T.Problem, _, Some{acc}))
          == Some{List.reverse.go(&2, T.Problem, more, one <> acc)}
          : Maybe<&2, List<&2, T.Problem>>}
      all_read(more, one <> acc)

def Laws.problems_given(problems):
  %Equal.sym(Value.Json,
    Value.reverse(Value.arr_of.go(~T.Problem, ~T.entry, problems, Value.JNil{}),
      Value.JNil{}), listed(problems), all_written(problems, Value.JNil{})) :
    {T.why.of(Value.as_list(~T.Problem, ~T.problem_of, Value.JArr{_}),
      Value.JArr{_}) == T.Problems{problems} : T.Why}
  %Equal.sym(Maybe<&2, List<&2, T.Problem>>,
    Value.as_list.go(~T.Problem, ~T.problem_of, listed(problems), Some{[]}),
    Some{List.reverse.go(&2, T.Problem, problems, [])}, all_read(problems, [])) :
    {T.why.of(Value.as_list.turn(T.Problem, _), Value.JArr{listed(problems)})
      == T.Problems{problems} : T.Why}
  Equal.cong(List<&2, T.Problem>, T.Why, all => T.Problems{all},
    List.reverse(&2, T.Problem, List.reverse.go(&2, T.Problem, problems, [])),
    problems, back(T.Problem, problems))

def Laws.errors_named(shape, docs):
  (Objects.object_first(D.reshaped(shape, docs), "HTTPValidationError"),
    Objects.object_first(D.reshaped(shape, docs), "HTTPRefusal"))

def Laws.paths_unchanged(_title, _version, _shape, _docs):
  {==}

def Laws.kept_as_given(_shape, _told):
  {==}
