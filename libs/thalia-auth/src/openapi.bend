# Which requests a list of entries opens, and the OpenAPI document of an API
# that is behind the token: it is read, told that the operations that aren't
# open need one, and written
# again. What isn't understood is left as it is, and nothing that was there is
# taken out or moved.
#
# Trusted, not proved: that ezjson reads a JSON text as the value it says, and
# writes a value back so that all of it that wasn't changed here says the same.
# A document that was added to is written anew, so its blanks and the escapes in
# its texts may be others than were sent.
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value

# --- what is open ---

# whether a text is one of these
def among(+txt: String, texts: List<&2, String>) -> Bool:
  match texts:
    case Nil{}:
      False{}
    case Con{one, more}:
      Bool.or(String.eq(txt, one), among(txt, more))

# whether a character is one of a text's
def held(+ch: Char, txt: String) -> Bool:
  match txt:
    case SNil{}:
      False{}
    case SCon{one, more}:
      Bool.or(Char.is_eq(ch, one), held(ch, more))

# what an entry has before its first blank: the method it names
def verb_of.at(blank: Bool, ch: Char, rest: String) -> String:
  match blank:
    case True{}:
      ""
    case False{}:
      SCon{ch, rest}

# the method an entry names: all of it, when it has no blank
def verb_of(entry: String) -> String:
  match entry:
    case SNil{}:
      ""
    case SCon{+ch, more}:
      verb_of.at(Char.is_eq(' ', ch), ch, verb_of(more))

# what an entry has after its first blank, when this is it
def path_of.at(blank: Bool, after: String, rest: String) -> String:
  match blank:
    case True{}:
      after
    case False{}:
      rest

# the path an entry names with a method: "" when it has no blank
def path_of(entry: String) -> String:
  match entry:
    case SNil{}:
      ""
    case SCon{ch, +more}:
      path_of.at(Char.is_eq(' ', ch), more, path_of(more))

# whether this can be a method: not empty, and no path
def method_like(+verb: String) -> Bool:
  Bool.and(Bool.not(String.is_empty(verb)),
    Bool.not(String.starts_with(verb, "/")))

# whether a path is one a request can have: from the root, or the `*` of
# `OPTIONS *`
def rooted(+path: String) -> Bool:
  Bool.or(String.starts_with(path, "/"), String.eq(path, "*"))

# whether a request's method is the one an entry names, letter for letter
# (RFC 9110 §9.1). HEAD goes with GET, as thalia answers it
# (thalia's laws/HeadIsAnsweredAsGet.bend)
def names(+verb: String, +method: String) -> Bool:
  Bool.or(String.eq(method, verb),
    Bool.and(String.eq(verb, "GET"), String.eq(method, "HEAD")))

# whether an entry that names a method opens a request of this method and path
def allows(+entry: String, method: String, path: String) -> Bool:
  +verb = verb_of(entry)
  +at = path_of(entry)
  Bool.and(method_like(verb), Bool.and(names(verb, method),
    Bool.and(String.eq(path, at), rooted(at))))

# whether one of these entries does
def allowed(
  open: List<&2, String>,
  +method: String,
  +path: String
) -> Bool:
  match open:
    case Nil{}:
      False{}
    case Con{entry, more}:
      Bool.or(allows(entry, method, path), allowed(more, method, path))

# whether a request of this method and path is open: an entry is the path, or
# names the method and the path
def opens(+open: List<&2, String>, method: String, +path: String) -> Bool:
  Bool.or(among(path, open), allowed(open, method, path))

# the characters that a path has as they are, without `%` (RFC 3986 §3.3). The
# braces of a template aren't among them
def unencoded() -> String:
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-._~!$&'()*+,;=:@/"

# whether a path is written only with those
def plain(path: String) -> Bool:
  match path:
    case SNil{}:
      True{}
    case SCon{ch, more}:
      Bool.and(held(ch, unencoded()), plain(more))

# whether the document says that a path of its is open for every method: it is
# listed, and a client sends it as it is written there
def said_open(open: List<&2, String>, +path: String) -> Bool:
  Bool.and(among(path, open), plain(path))

# whether it says so of one operation: the path's, asked with this method
def said_open.at(
  open: List<&2, String>,
  method: String,
  +path: String
) -> Bool:
  Bool.and(opens(open, method, path), plain(path))

# --- what is added ---

# what the scheme is called
def scheme_name() -> String:
  "HTTPBearer"

# the scheme (OpenAPI 3.1 §4.8.27)
def scheme() -> Value.Json:
  Json.obj([("type", Json.str("http")), ("scheme", Json.str("bearer"))])

# what an operation that needs the token says of it (OpenAPI 3.1 §4.8.30)
def requirement() -> Value.Json:
  Json.arr([Json.obj([(scheme_name(), Json.arr([]))])])

# the shape of a refusal, an object with a text as its `detail`: written where
# it is used, so that it takes no name among the API's own shapes
def refusal() -> Value.Json:
  Json.obj([("type", Json.str("object")),
    ("properties", Json.obj([("detail",
      Json.obj([("type", Json.str("string"))]))])),
    ("required", Json.arr([Json.str("detail")]))])

# the answer such an operation has beside its own
def unauthorized(+shape: Value.Json) -> Value.Json:
  Json.obj([("description", Json.str("Not authenticated")),
    ("content", Json.obj([("application/json", Json.obj([("schema", shape)]))]))])

# --- objects, as their members in order ---

# the cells of these members
def cells(members: List<&2, Value.Member()>) -> Value.Json:
  match members:
    case Nil{}:
      Value.JNil{}
    case Con{(name, value), more}:
      Value.JPair{name, value, cells(more)}

# the object of these members
def object(members: List<&2, Value.Member()>) -> Value.Json:
  Value.JObj{cells(members)}

# the JSON type of a value, told by the first character it is written with
def kind.at(text: String) -> String:
  match text:
    case SCon{+ch, _}:
      Bool.pick(String, Char.is_eq(ch, '"'), "string",
        Bool.pick(String, Char.is_eq(ch, '{'), "object",
          Bool.pick(String, Char.is_eq(ch, '['), "array",
            Bool.pick(String, Bool.or(Char.is_eq(ch, 't'), Char.is_eq(ch, 'f')),
              "boolean",
              Bool.pick(String, Char.is_eq(ch, 'n'), "null", "number")))))
    case SNil{}:
      "null"

# the shape of a value of this JSON type, and no more of it
def typed(kind: String) -> Value.Json:
  Json.obj([("type", Json.str(kind))])

# the shape of each member of a body: its JSON type
def properties(members: List<&2, Value.Member()>) -> List<&2, Value.Member()>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(name, value), more}:
      (name, typed(kind.at(Json.print(value)))) <> properties(more)

# the names of the members of a body
def names_of(members: List<&2, Value.Member()>) -> List<&2, Value.Json>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(name, _), more}:
      Json.str(name) <> names_of(more)

# the shape of an object with these members, all of them there
def shaped(+members: List<&2, Value.Member()>) -> Value.Json:
  Json.obj([("type", Json.str("object")),
    ("properties", object(properties(members))),
    ("required", Json.arr(names_of(members)))])

# the shape, of a body that is an object or of another value
def schema.at(is_object: Bool, kind: String, +body: Value.Json) -> Value.Json:
  match is_object:
    case True{}:
      shaped(Json.members(body))
    case False{}:
      typed(kind)

# the shape of a refusal's body, read off the body itself: an object's members
# each with its JSON type and all required, any other value its type
def schema_of(+body: Value.Json) -> Value.Json:
  +kind = kind.at(Json.print(body))
  schema.at(String.eq(kind, "object"), kind, body)

# the value of the first member of a name
def find.at(
  hit: Bool,
  value: Value.Json,
  rest: Unit -> Maybe<&2, Value.Json>
) -> Maybe<&2, Value.Json>:
  match hit:
    case True{}:
      Some{value}
    case False{}:
      rest(Unit{})

# the value of the first member of this name
def find(
  +name: String,
  members: List<&2, Value.Member()>
) -> Maybe<&2, Value.Json>:
  match members:
    case Nil{}:
      None{}
    case Con{(one, value), more}:
      find.at(String.eq(one, name), value, _u => find(name, more))

# whether there is a member of this name
def has(+name: String, members: List<&2, Value.Member()>) -> Bool:
  match members:
    case Nil{}:
      False{}
    case Con{(one, _), more}:
      Bool.or(String.eq(one, name), has(name, more))

# these members, then one more
def appended(
  members: List<&2, Value.Member()>,
  name: String,
  value: Value.Json
) -> List<&2, Value.Member()>:
  match members:
    case Nil{}:
      [(name, value)]
    case Con{one, more}:
      one <> appended(more, name, value)

# the first member of a name gets this value
def put.at(
  hit: Bool,
  one: String,
  old: Value.Json,
  value: Value.Json,
  more: List<&2, Value.Member()>,
  rest: Unit -> List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match hit:
    case True{}:
      (one, value) <> more
    case False{}:
      (one, old) <> rest(Unit{})

# these members with that of this name set: in its place, or as the last
def put(
  +name: String,
  +value: Value.Json,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match members:
    case Nil{}:
      [(name, value)]
    case Con{(+one, old), +more}:
      put.at(String.eq(one, name), one, old, value, more,
        _u => put(name, value, more))

# --- an operation ---

# a schema that admits what `old` does, and the plugin's refusal too: thalia
# tells of two shapes under one status so
def either(+shape: Value.Json, old: Value.Json) -> Value.Json:
  Json.obj([("anyOf", Json.arr([old, shape]))])

# the members of a media type, its schema admitting the refusal too: one without
# a schema admits any body as it is
def media.at(
  +shape: Value.Json,
  found: Maybe<&2, Value.Json>,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match found:
    case None{}:
      members
    case Some{old}:
      put("schema", either(shape, old), members)

# a media type, told of the refusal
def media(+shape: Value.Json, +value: Value.Json) -> Value.Json:
  match value:
    case Value.JObj{pairs}:
      +members = Json.members(Value.JObj{pairs})
      object(media.at(shape, find("schema", members), members))
    case _:
      value

# the members of `content`: its JSON admits the refusal too, or is added for it
def content.at(
  +shape: Value.Json,
  found: Maybe<&2, Value.Json>,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match found:
    case None{}:
      appended(members, "application/json",
        Json.obj([("schema", shape)]))
    case Some{old}:
      put("application/json", media(shape, old), members)

# `content`, told of the refusal
def content(+shape: Value.Json, +value: Value.Json) -> Value.Json:
  match value:
    case Value.JObj{pairs}:
      +members = Json.members(Value.JObj{pairs})
      object(content.at(shape, find("application/json", members), members))
    case _:
      value

# the members of an answer: one without `content` says nothing of its body, and
# is left so
def response.at(
  +shape: Value.Json,
  found: Maybe<&2, Value.Json>,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match found:
    case None{}:
      members
    case Some{old}:
      put("content", content(shape, old), members)

# the 401 that an operation has already, told of the plugin's body beside its
# own: its description stays
def response(+shape: Value.Json, +value: Value.Json) -> Value.Json:
  match value:
    case Value.JObj{pairs}:
      +members = Json.members(Value.JObj{pairs})
      object(response.at(shape, find("content", members), members))
    case _:
      value

# the answers with a 401 that admits the plugin's: a new one, or the one there
def refusing.at(
  +shape: Value.Json,
  found: Maybe<&2, Value.Json>,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match found:
    case None{}:
      appended(members, "401", unauthorized(shape))
    case Some{old}:
      put("401", response(shape, old), members)

# such answers
def refusing(+shape: Value.Json, +members: List<&2, Value.Member()>) -> List<&2, Value.Member()>:
  refusing.at(shape, find("401", members), members)

# the answers of an operation that needs the token
def answers(+shape: Value.Json, +value: Value.Json) -> Value.Json:
  match value:
    case Value.JObj{pairs}:
      object(refusing(shape, Json.members(Value.JObj{pairs})))
    case _:
      value

# a member of an operation: its `responses` get the 401
def refusable.at(+shape: Value.Json, responses: Bool, value: Value.Json) -> Value.Json:
  match responses:
    case True{}:
      answers(shape, value)
    case False{}:
      value

# the members of an operation, the answers with the 401
def refusable(
  +shape: Value.Json,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(+name, value), more}:
      (name, refusable.at(shape, String.eq(name, "responses"), value))
        <> refusable(shape, more)

# an operation that says who may ask is left as it is
def secured.at(
  +shape: Value.Json,
  told: Bool,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match told:
    case True{}:
      members
    case False{}:
      appended(refusable(shape, members), "security", requirement())

# the members of an operation that needs the token
def secured(
  +shape: Value.Json,
  +members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  secured.at(shape, has("security", members), members)

# an operation that needs the token
def operation(+shape: Value.Json, +value: Value.Json) -> Value.Json:
  match value:
    case Value.JObj{pairs}:
      object(secured(shape, Json.members(Value.JObj{pairs})))
    case _:
      value

# --- paths ---

# the members of a path item that are operations (OpenAPI 3.1 §4.8.9)
def methods() -> List<&2, String>:
  ["get", "put", "post", "delete", "options", "head", "patch", "trace"]

# a member of a path item
def method.at(+shape: Value.Json, is_method: Bool, value: Value.Json) -> Value.Json:
  match is_method:
    case True{}:
      operation(shape, value)
    case False{}:
      value

# the members of a path item of which not every operation is open: those that
# aren't need the token
def item.members(
  +shape: Value.Json,
  +open: List<&2, String>,
  +path: String,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(+name, value), more}:
      (name, method.at(shape, Bool.and(among(name, methods()),
          Bool.not(said_open.at(open, String.to_upper(name), path))), value))
        <> item.members(shape, open, path, more)

# such a path item
def item(
  +shape: Value.Json,
  open: List<&2, String>,
  path: String,
  +value: Value.Json
) -> Value.Json:
  match value:
    case Value.JObj{pairs}:
      object(item.members(shape, open, path, Json.members(Value.JObj{pairs})))
    case _:
      value

# a path item: that of a path open for every method is left as it is
def path.at(
  +shape: Value.Json,
  free: Bool,
  open: List<&2, String>,
  path: String,
  value: Value.Json
) -> Value.Json:
  match free:
    case True{}:
      value
    case False{}:
      item(shape, open, path, value)

# the members of `paths`
def paths(
  +shape: Value.Json,
  +open: List<&2, String>,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(+path, value), more}:
      (path, path.at(shape, said_open(open, path), open, path, value))
        <> paths(shape, open, more)

# --- what is open by route ---

# a method and a path or target, as data that may be read more than once; it is
# what thalia's `T.asked` takes
def Line() -> Data:
  Sigma<&2, &2, String, _ => String>

# whether a route of this id is one that is opened: "" never is, and no route
# isn't
def listed(open: List<&2, String>, id: Maybe<&2, String>) -> Bool:
  match id:
    case None{}:
      False{}
    case Some{+id}:
      Bool.and(Bool.not(String.is_empty(id)), among(id, open))

# these operations, with this one first when it is wanted
def kept(
  wanted: Bool,
  line: Line(),
  rest: List<&2, Line()>
) -> List<&2, Line()>:
  match wanted:
    case True{}:
      line <> rest
    case False{}:
      rest

# the operations among a path item's members, each by its method, in capitals,
# and the path, before these
def operations.of(
  +path: String,
  members: List<&2, Value.Member()>,
  rest: List<&2, Line()>
) -> List<&2, Line()>:
  match members:
    case Nil{}:
      rest
    case Con{(+name, _), more}:
      kept(among(name, methods()), (String.to_upper(name), path),
        operations.of(path, more, rest))

# those of a path item
def operations.at(
  path: String,
  value: Value.Json,
  rest: List<&2, Line()>
) -> List<&2, Line()>:
  match value:
    case Value.JObj{pairs}:
      operations.of(path, Json.members(Value.JObj{pairs}), rest)
    case _:
      rest

# those of the members of `paths`
def operations(members: List<&2, Value.Member()>) -> List<&2, Line()>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(path, value), more}:
      operations.at(path, value, operations(more))

# the operations that are open, given the id of the route of each, in their
# order: one that no id is given for isn't
def freed(
  +open: List<&2, String>,
  lines: List<&2, Line()>,
  ids: List<&2, Maybe<&2, String>>
) -> List<&2, Line()>:
  match lines ids:
    case Con{line, lines} Con{id, ids}:
      kept(listed(open, id), line, freed(open, lines, ids))
    case _ _:
      Nil{}

# whether an operation is one of these
def among_lines(
  +method: String,
  +path: String,
  lines: List<&2, Line()>
) -> Bool:
  match lines:
    case Nil{}:
      False{}
    case Con{(one, at), more}:
      Bool.or(Bool.and(String.eq(method, one), String.eq(path, at)),
        among_lines(method, path, more))

# the members of a path item: every operation that isn't among the open ones
# needs the token
def route.members(
  +shape: Value.Json,
  +free: List<&2, Line()>,
  +path: String,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(+name, value), more}:
      (name, method.at(shape, Bool.and(among(name, methods()),
          Bool.not(among_lines(String.to_upper(name), path, free))), value))
        <> route.members(shape, free, path, more)

# such a path item
def route.item(
  +shape: Value.Json,
  free: List<&2, Line()>,
  path: String,
  +value: Value.Json
) -> Value.Json:
  match value:
    case Value.JObj{pairs}:
      object(route.members(shape, free, path, Json.members(Value.JObj{pairs})))
    case _:
      value

# the members of `paths`, judged by operation
def routes(
  +shape: Value.Json,
  +free: List<&2, Line()>,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(+path, value), more}:
      (path, route.item(shape, free, path, value)) <> routes(shape, free, more)

# the members of `paths` for a list of ids that are opened: `asked`, asked
# once for all of the operations, says which route each is
def by_route(
  +shape: Value.Json,
  asked: List<&2, Line()> -> List<&2, Maybe<&2, String>>,
  open: List<&2, String>,
  +members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  routes(shape, freed(open, operations(members), asked(operations(members))),
    members)

# --- the document ---

# what is done with the members of `paths`
def Walk() -> Type:
  List<&2, Value.Member()> -> List<&2, Value.Member()>

# `securitySchemes` with the scheme, unless one of its name is there
def schemes.at(
  there: Bool,
  members: List<&2, Value.Member()>
) -> Maybe<&2, Value.Json>:
  match there:
    case True{}:
      None{}
    case False{}:
      Some{object(appended(members, scheme_name(), scheme()))}

# `securitySchemes` with the scheme, None when it isn't understood
def schemes(+value: Value.Json) -> Maybe<&2, Value.Json>:
  match value:
    case Value.JObj{pairs}:
      +members = Json.members(Value.JObj{pairs})
      schemes.at(has(scheme_name(), members), members)
    case _:
      None{}

# `components` with these as its `securitySchemes`
def components.with(
  made: Maybe<&2, Value.Json>,
  members: List<&2, Value.Member()>
) -> Maybe<&2, Value.Json>:
  match made:
    case Some{value}:
      Some{object(put("securitySchemes", value, members))}
    case None{}:
      None{}

# `components` with the scheme, None when it isn't understood
def components(+value: Value.Json) -> Maybe<&2, Value.Json>:
  match value:
    case Value.JObj{pairs}:
      +members = Json.members(Value.JObj{pairs})
      components.with(
        schemes(Maybe.default(&2, Value.Json,
          find("securitySchemes", members), object([]))),
        members)
    case _:
      None{}

# the document with its paths and components told of the token
def made(
  components: Maybe<&2, Value.Json>,
  walk: Walk(),
  paths_at: Value.Json,
  members: List<&2, Value.Member()>
) -> Maybe<&2, Value.Json>:
  match components:
    case Some{value}:
      Some{object(put("components", value,
        put("paths", object(walk(Json.members(paths_at))), members)))}
    case None{}:
      None{}

# a document that has `paths` as an object
def with_paths(
  found: Maybe<&2, Value.Json>,
  walk: Walk(),
  +members: List<&2, Value.Member()>
) -> Maybe<&2, Value.Json>:
  match found:
    case Some{Value.JObj{pairs}}:
      made(
        components(Maybe.default(&2, Value.Json, find("components", members),
          object([]))),
        walk, Value.JObj{pairs}, members)
    case _:
      None{}

# a document that says who may ask for all of it isn't understood
def document.at(
  told: Bool,
  walk: Walk(),
  +members: List<&2, Value.Member()>
) -> Maybe<&2, Value.Json>:
  match told:
    case True{}:
      None{}
    case False{}:
      with_paths(find("paths", members), walk, members)

# the document that asks for the token, None when this one isn't understood
def document(
  walk: Walk(),
  +value: Value.Json
) -> Maybe<&2, Value.Json>:
  match value:
    case Value.JObj{pairs}:
      +members = Json.members(Value.JObj{pairs})
      document.at(has("security", members), walk, members)
    case _:
      None{}

# --- the reply ---

# the text of the new document, or the old one when there is none
def printed(made: Maybe<&2, Value.Json>, old: String) -> String:
  match made:
    case Some{value}:
      Json.print(value)
    case None{}:
      old

# a body that was read as JSON, or wasn't
def read(
  parsed: Maybe<&2, Value.Json>,
  walk: Walk(),
  old: String
) -> String:
  match parsed:
    case Some{value}:
      printed(document(walk, value), old)
    case None{}:
      old

# the body of the reply that has the document
def body(walk: Walk(), +text: String) -> String:
  read(Json.parse(text), walk, text)

# only a 200 has the document
def answered(
  ok: Bool,
  walk: Walk(),
  status: U32,
  headers: List<&2, Http.Header>,
  text: String
) -> Http.Reply:
  match ok:
    case True{}:
      Http.Reply{status, headers, body(walk, text)}
    case False{}:
      Http.Reply{status, headers, text}

# the reply to a request for /openapi.json as it is sent
def shown(walk: Walk(), reply: Http.Reply) -> Http.Reply:
  match reply:
    case Http.Torn{why}:
      Http.Torn{why}
    case Http.Reply{+status, headers, text}:
      answered(U32.is_eq(status, 200), walk, status, headers, text)
