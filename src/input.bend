# What a route is given: its declared inputs, wherever in the request they come
# from, read and handed to its handler one after the other.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/shape.bend as S
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/check.bend as Check
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/quick.bend as Quick
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/walk.bend as Walk
import 0x1d969078bbb1eeb313c5a7038755bf9a/src/flat.bend as Flat
import ./cookies.bend as Cookies
import ./unicode.bend as Unicode

# where in a request an input is
type Place is Data:
  Path{}
  Query{}
  Header{}
  Cookie{}
  Body{}

# an input of a route
type Input is Data:
  Input{place: Place, field: S.Field}

# a request, as far as inputs are read from it. The body is None when it is no
# JSON object
type Asked is Data:
  Asked{path: List<&2, Qs.Kv()>, query: List<&2, Qs.Kv()>,
    headers: List<&2, Http.Header>, body: Maybe<&2, Value.Json>}

# --- the type of a handler ---

# a function of the inputs, in the order they are declared. They are data, so
# it may use each as often as it likes: `def show(+id: U32) -> ...`
def Takes(inputs: List<&2, Input>, R: Type) -> Type:
  match inputs:
    case Nil{}:
      R
    case Con{Input{_, S.Field{_, _, presence, shape}}, more}:
      @+value: S.Held(presence, S.Of(shape)) -> Takes(more, R)

# the values of the inputs together
def Given(inputs: List<&2, Input>) -> Data:
  match inputs:
    case Nil{}:
      Unit
    case Con{Input{_, S.Field{_, _, presence, shape}}, more}:
      Sigma<&2, &2, S.Held(presence, S.Of(shape)), _ => Given(more)>

# a handler run on these values
def run(
  inputs: List<&2, Input>,
  -R: Type,
  handler: Takes(inputs, R),
  given: Given(inputs)
) -> R:
  match inputs given:
    case Nil{} _:
      handler
    case Con{Input{_, S.Field{_, _, presence, shape}}, more} Tuple{+value, others}:
      run(more, R, handler(value), others)

# --- where inputs are ---

# how a document, and what tells of an error, call a place
def place.name(place: Place) -> String:
  match place:
    case Path{}:
      "path"
    case Query{}:
      "query"
    case Header{}:
      "header"
    case Cookie{}:
      "cookie"
    case Body{}:
      "body"

# whether two places are the same
def same(one: Place, two: Place) -> Bool:
  match one two:
    case Path{} Path{}:
      True{}
    case Query{} Query{}:
      True{}
    case Header{} Header{}:
      True{}
    case Cookie{} Cookie{}:
      True{}
    case Body{} Body{}:
      True{}
    case _ _:
      False{}

# a list with one more at its start, or not
def with(-A: Data, cond: Bool, item: A, more: List<&2, A>) -> List<&2, A>:
  match cond:
    case True{}:
      item <> more
    case False{}:
      more

# the names of the inputs from there
def names(+from: Place, inputs: List<&2, Input>) -> List<&2, String>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{Input{place, S.Field{name, _, _, _}}, more}:
      with(String, same(place, from), name, names(from, more))

# --- looking up ---

# a text as JSON
def text(given: Maybe<&2, String>) -> Maybe<&2, Value.Json>:
  match given:
    case None{}:
      None{}
    case Some{txt}:
      Some{Json.str(txt)}

# all the values a query has for a name
def every(pairs: List<&2, Qs.Kv()>, +name: String) -> List<&2, Value.Json>:
  match pairs:
    case Nil{}:
      Nil{}
    case Con{(key, value), more}:
      with(Value.Json, String.eq(key, name), Json.str(value), every(more, name))

# those values as a list, when there are any
def some.list(found: List<&2, Value.Json>) -> Maybe<&2, Value.Json>:
  match found:
    case Nil{}:
      None{}
    case found:
      Some{Json.arr(found)}

# what a query gives for a name: its last value, or for a list all of them
def in.query(
  shape: S.Shape,
  +pairs: List<&2, Qs.Kv()>,
  +name: String
) -> Maybe<&2, Value.Json>:
  match shape:
    case S.Many{_}:
      some.list(every(pairs, name))
    case S.Named{_, of}:
      in.query(of, pairs, name)
    case S.Opt{of}:
      in.query(of, pairs, name)
    case _:
      text(Qs.get(pairs, name))

# the first of some values
def head(found: List<&2, Value.Json>) -> Maybe<&2, Value.Json>:
  match found:
    case Nil{}:
      None{}
    case Con{value, _}:
      Some{value}

# what the cookies give for a name: its first value, or for a list all of them
def in.cookie(
  shape: S.Shape,
  +pairs: List<&2, Qs.Kv()>,
  +name: String
) -> Maybe<&2, Value.Json>:
  match shape:
    case S.Many{_}:
      some.list(every(pairs, name))
    case S.Named{_, of}:
      in.cookie(of, pairs, name)
    case S.Opt{of}:
      in.cookie(of, pairs, name)
    case _:
      head(every(pairs, name))

# --- headers ---
#
# A header's name is the same in small letters and in capitals. These compare
# it as it was sent with a name in small letters, and make no copy of it

# the rest of `alike`, when the first letters are the same
def alike.on(same: Bool, rest: Unit -> Bool) -> Bool:
  match same:
    case True{}:
      rest(Unit{})
    case False{}:
      False{}

# whether a name is in small letters this one, up to the first letter that says
# it isn't
def alike(name: String, want: String) -> Bool:
  match name want:
    case SNil{} SNil{}:
      True{}
    case SCon{char, rest} SCon{wanted, more}:
      alike.on(Char.is_eq(Char.to_lower(char), wanted), _u => alike(rest, more))
    case _ _:
      False{}

# the last value of the headers of this name
def latest(
  headers: List<&2, Http.Header>,
  +want: String
) -> Maybe<&2, String>:
  match headers:
    case Nil{}:
      None{}
    case Con{Http.H{name, value}, more}:
      Qs.get.pick(latest(more, want), value, alike(name, want))

# all their values
def values(
  headers: List<&2, Http.Header>,
  +want: String
) -> List<&2, Value.Json>:
  match headers:
    case Nil{}:
      Nil{}
    case Con{Http.H{name, value}, more}:
      with(Value.Json, alike(name, want), Json.str(value), values(more, want))

# what the headers give for a name in small letters: its last value, or for a
# list all of them, as `in.query` does of them with names in small letters
def in.header(
  shape: S.Shape,
  +headers: List<&2, Http.Header>,
  +want: String
) -> Maybe<&2, Value.Json>:
  match shape:
    case S.Many{_}:
      some.list(values(headers, want))
    case S.Named{_, of}:
      in.header(of, headers, want)
    case S.Opt{of}:
      in.header(of, headers, want)
    case _:
      text(latest(headers, want))

# `once`, or one more when this one is it and another follows
def again.on(
  is_it: Bool,
  once: Unit -> Bool,
  twice: Unit -> Bool
) -> Bool:
  match is_it:
    case True{}:
      once(Unit{})
    case False{}:
      twice(Unit{})

# whether one of the headers has this name
def among(headers: List<&2, Http.Header>, +want: String) -> Bool:
  match headers:
    case Nil{}:
      False{}
    case Con{Http.H{name, _}, more}:
      again.on(alike(name, want), _u => True{}, _v => among(more, want))

# whether two of them have
def again(headers: List<&2, Http.Header>, +want: String) -> Bool:
  match headers:
    case Nil{}:
      False{}
    case Con{Http.H{name, _}, +more}:
      again.on(alike(name, want), _u => among(more, want),
        _v => again(more, want))

# whether a request has one of these inputs' headers twice, in any letters
def twice(inputs: List<&2, Input>, +headers: List<&2, Http.Header>) -> Bool:
  match inputs:
    case Nil{}:
      False{}
    case Con{Input{Header{}, S.Field{name, _, _, _}}, more}:
      Bool.or(again(headers, String.to_lower(name)), twice(more, headers))
    case Con{_, more}:
      twice(more, headers)

# what a body gives for a name
def in.body(
  body: Maybe<&2, Value.Json>,
  +name: String
) -> Maybe<&2, Value.Json>:
  match body:
    case None{}:
      None{}
    case Some{value}:
      Check.member(value, name)

# what a request gives for an input
def look(
  place: Place,
  asked: Asked,
  shape: S.Shape,
  name: String
) -> Maybe<&2, Value.Json>:
  match place asked:
    case Path{} Asked{path, _, _, _}:
      text(Qs.get(path, name))
    case Query{} Asked{_, query, _, _}:
      in.query(shape, query, name)
    case Header{} Asked{_, _, headers, _}:
      in.header(shape, headers, String.to_lower(name))
    case Cookie{} Asked{_, _, headers, _}:
      in.cookie(shape, Cookies.cookies(headers), name)
    case Body{} Asked{_, _, _, body}:
      in.body(body, name)

# what an input was looked for in, as pydantic tells it: the body, and nothing
# for a query, a header or a cookie
def source(place: Place, asked: Asked) -> Value.Json:
  match place asked:
    case Body{} Asked{_, _, _, Some{body}}:
      body
    case _ _:
      Json.null()

# --- the body ---

def body.at(
  way: List<&2, Value.Json>,
  is_empty: Bool,
  got: Maybe<&2, Value.Json>
) -> Check.Read<Value.Json>:
  match is_empty got:
    case True{} _:
      Check.Wrong{[Check.missing(way, Json.null())]}
    case _ None{}:
      Check.Wrong{[Check.no_json(way)]}
    case _ Some{+value}:
      Check.after(Value.Json, Check.not.record(Check.At{way, value}),
        Check.Good{value})

# a body's JSON, by whether its octets say only characters
def body.json(ok: Bool, len: U32, words: Array<U32>) -> Maybe<&2, Value.Json>:
  match ok:
    case True{}:
      Json.parse_octets(len, words)
    case False{}:
      None{}

# the same, once the octets were looked at
def body.parsed(len: U32, got: Array<U32> & Bool) -> Maybe<&2, Value.Json>:
  (words, ok) = got
  body.json(ok, len, words)

# a body as an object, or what is wrong with it
def body.read(octets: Bytes.Bytes) -> Check.Read<Value.Json>:
  Bytes.Bytes{+len, words} = octets
  body.at([Json.str("body")], U32.is_zero(len), body.parsed(len, Unicode.scan(len, words)))

# a body that inputs with these names are in; one that none is in isn't looked at
def body.for(
  names: List<&2, String>,
  octets: Bytes.Bytes
) -> Check.Read<Value.Json>:
  match names:
    case Nil{}:
      Check.Good{Json.null()}
    case _:
      body.read(octets)

# what a member of a body that no input is for is told of with
def stray(+key: String, value: Value.Json) -> Value.Json:
  Check.wrong("extra_forbidden", [Json.str(key), Json.str("body")],
    "Extra inputs are not permitted", value, Nil{})

# the members of a body that no input is for: a name typed wrong is told, not
# left out
def strays(body: Value.Json, +known: List<&2, String>) -> List<&2, Value.Json>:
  match body:
    case Value.JObj{members}:
      strays(members, known)
    case Value.JPair{+key, value, more}:
      with(Value.Json,
        Bool.not(List.contains(~String, ~String.eq, known, key)),
        stray(key, value), strays(more, known))
    case Value.JBind{src, n, value, more}:
      +key = Value.span.text(src, n)
      with(Value.Json,
        Bool.not(List.contains(~String, ~String.eq, known, key)),
        stray(key, value), strays(more, known))
    case _:
      Nil{}

# `strays` as a loop, after those found, which are the last first: a body may
# have any number of members
def strays.loop(
  body: Value.Json,
  +known: List<&2, String>,
  done: List<&2, Value.Json>
) -> List<&2, Value.Json>:
  match body:
    case Value.JObj{members}:
      strays.loop(members, known, done)
    case Value.JPair{+key, value, more}:
      strays.loop(more, known, with(Value.Json,
        Bool.not(List.contains(~String, ~String.eq, known, key)),
        stray(key, value), done))
    case Value.JBind{src, n, value, more}:
      +key = Value.span.text(src, n)
      strays.loop(more, known, with(Value.Json,
        Bool.not(List.contains(~String, ~String.eq, known, key)),
        stray(key, value), done))
    case _:
      List.reverse(&2, Value.Json, done)

# what is told of the body inputs whose names the body has twice
def doubled(
  +body: Value.Json,
  names: List<&2, String>
) -> List<&2, Value.Json>:
  match names:
    case Nil{}:
      Nil{}
    case Con{+name, more}:
      List.append(&2, Value.Json,
        Check.repeated([Json.str(name), Json.str("body")], body, name),
        doubled(body, more))

# what a body has too much: the names of no input, then those that came twice
def beyond(+body: Value.Json, +known: List<&2, String>) -> List<&2, Value.Json>:
  Flat.append(Value.Json, strays.loop(body, known, Nil{}), doubled(body, known))

# --- reading them ---

# an input's value. In a body that is no object it isn't looked for: that has
# been told of. A body's JSON mostly fits as it is, so it is read quickly; what
# is in a path, a query, a header or a cookie is a text
def one(
  place: Place,
  +presence: S.Presence,
  +shape: S.Shape,
  +name: String,
  +asked: Asked
) -> Check.Read<S.Held(presence, S.Of(shape))>:
  match place asked:
    case Body{} Asked{_, _, _, None{}}:
      Check.Wrong{Nil{}}
    case Body{} +asked:
      Quick.field(presence, shape,
        [Json.str(name), Json.str(place.name(Body{}))],
        look(Body{}, asked, shape, name), source(Body{}, asked))
    case +place +asked:
      Flat.field(presence, shape,
        [Json.str(name), Json.str(place.name(place))],
        look(place, asked, shape, name), source(place, asked))

# what was read, with the errors found after it
def before(
  -A: Data,
  got: Check.Read<A>,
  errors: List<&2, Value.Json>
) -> Check.Read<A>:
  match got errors:
    case got Nil{}:
      got
    case Check.Good{_} errors:
      Check.Wrong{errors}
    case Check.Wrong{more} errors:
      Check.Wrong{Flat.append(Value.Json, more, errors)}

# the values of the inputs, or all that is wrong with them
def gather(
  inputs: List<&2, Input>,
  +asked: Asked
) -> Check.Read<Given(inputs)>:
  match inputs:
    case Nil{}:
      Check.Good{Unit{}}
    case Con{Input{place, S.Field{+name, _, +presence, +shape}}, +more}:
      Flat.both(S.Held(presence, S.Of(shape)), Given(more),
        one(place, presence, shape, name, asked), gather(more, asked))

# the values of the inputs with the body that was read, or all that is wrong
# with either: what is too much comes last, the names of no input and then
# those that came twice
def take(
  +inputs: List<&2, Input>,
  path: List<&2, Qs.Kv()>,
  query: List<&2, Qs.Kv()>,
  headers: List<&2, Http.Header>,
  body: Check.Read<Value.Json>,
  +known: List<&2, String>
) -> Check.Read<Given(inputs)>:
  match body:
    case Check.Wrong{errors}:
      Check.after(Given(inputs), errors,
        gather(inputs, Asked{path, query, headers, None{}}))
    case Check.Good{+body}:
      before(Given(inputs),
        gather(inputs, Asked{path, query, headers, Some{body}}),
        beyond(body, known))

# --- a body walked ---

# the body's inputs as the record its object is
def body.shape(inputs: List<&2, Input>) -> S.Shape:
  match inputs:
    case Nil{}:
      S.End{}
    case Con{Input{_, S.Field{name, says, presence, shape}}, more}:
      S.Row{name, says, presence, shape, body.shape(more)}

# the values of that record as the inputs' values
def body.given(inputs: List<&2, Input>, value: S.Of(body.shape(inputs))) -> Given(inputs):
  match inputs value:
    case Nil{} _:
      Unit{}
    case Con{Input{_, S.Field{_, _, _, _}}, more} Tuple{one, others}:
      (one, body.given(more, others))

# whether any input is in the body
def body.any(inputs: List<&2, Input>) -> Bool:
  match inputs:
    case Nil{}:
      False{}
    case Con{Input{Body{}, _}, _}:
      True{}
    case Con{_, more}:
      body.any(more)

# whether every input is in the body
def body.all(inputs: List<&2, Input>) -> Bool:
  match inputs:
    case Nil{}:
      False{}
    case Con{Input{Body{}, _}, Nil{}}:
      True{}
    case Con{Input{Body{}, _}, more}:
      body.all(more)
    case _:
      False{}

# the values of a route's inputs, with the body read as a value first
def given.tree(
  +inputs: List<&2, Input>,
  path: List<&2, Qs.Kv()>,
  query: List<&2, Qs.Kv()>,
  headers: List<&2, Http.Header>,
  octets: Bytes.Bytes
) -> Check.Read<Given(inputs)>:
  +known = names(Body{}, inputs)
  take(inputs, path, query, headers, body.for(known, octets), known)

# what the walk took, else what the reading of the parsed body gives
def given.walked(
  +inputs: List<&2, Input>,
  path: List<&2, Qs.Kv()>,
  query: List<&2, Qs.Kv()>,
  headers: List<&2, Http.Header>,
  len: U32,
  took: Walk.Took<S.Of(body.shape(inputs))>
) -> Check.Read<Given(inputs)>:
  match took:
    case Walk.Took{_, Some{value}}:
      Check.Good{body.given(inputs, value)}
    case Walk.Took{words, None{}}:
      given.tree(inputs, path, query, headers, Bytes.Bytes{len, words})

# a body whose octets say only characters is walked; another is no JSON
def given.scanned(
  +inputs: List<&2, Input>,
  path: List<&2, Qs.Kv()>,
  query: List<&2, Qs.Kv()>,
  headers: List<&2, Http.Header>,
  +len: U32,
  got: Array<U32> & Bool
) -> Check.Read<Given(inputs)>:
  match got:
    case Tuple{words, True{}}:
      given.walked(inputs, path, query, headers, len, Walk.read(body.shape(inputs), len, words))
    case Tuple{words, False{}}:
      given.tree(inputs, path, query, headers, Bytes.Bytes{len, words})

# a body that all inputs are in is walked
def given.walk(
  all: Bool,
  +inputs: List<&2, Input>,
  path: List<&2, Qs.Kv()>,
  query: List<&2, Qs.Kv()>,
  headers: List<&2, Http.Header>,
  octets: Bytes.Bytes
) -> Check.Read<Given(inputs)>:
  match all octets:
    case True{} Bytes.Bytes{+len, words}:
      given.scanned(inputs, path, query, headers, len, Unicode.scan(len, words))
    case False{} octets:
      given.tree(inputs, path, query, headers, octets)

# the values of a route's inputs from the parts of a path, a query, the
# headers and a body's octets
def given(
  +inputs: List<&2, Input>,
  path: List<&2, Qs.Kv()>,
  query: List<&2, Qs.Kv()>,
  headers: List<&2, Http.Header>,
  octets: Bytes.Bytes
) -> Check.Read<Given(inputs)>:
  given.walk(body.all(inputs), inputs, path, query, headers, octets)
