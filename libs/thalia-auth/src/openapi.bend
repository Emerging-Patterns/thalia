# The OpenAPI document of an API that is behind the token: it is read, told
# that the operations of the paths that aren't open need one, and written
# again. What isn't understood is left as it is, and nothing that was there is
# taken out or moved.
#
# Trusted, not proved: that ezjson reads a JSON text as the value it says, and
# writes a value back so that all of it that wasn't changed here says the same.
# A document that was added to is written anew, so its blanks and the escapes in
# its texts may be others than were sent.
import Base
import ezhttp@0.48.0.0/src/http.bend as Http
import ezjson@1.13.0.0/main.bend as Json
import ezjson@1.13.0.0/src/value.bend as Value

# --- the open paths ---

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

# whether the document says that a path of its is open: it is listed, and a
# client sends it as it is written there
def said_open(open: List<&2, String>, +path: String) -> Bool:
  Bool.and(among(path, open), plain(path))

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

# the answer such an operation has beside its own
def unauthorized() -> Value.Json:
  Json.obj([("description", Json.str("Not authenticated"))])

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

# these members, with this one at the end unless the name is there
def added(
  there: Bool,
  name: String,
  value: Value.Json,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match there:
    case True{}:
      members
    case False{}:
      appended(members, name, value)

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

# the answers of an operation that needs the token: a 401 too, unless it has
# one
def answers(+value: Value.Json) -> Value.Json:
  match value:
    case Value.JObj{pairs}:
      +members = Json.members(Value.JObj{pairs})
      object(added(has("401", members), "401", unauthorized(), members))
    case _:
      value

# a member of an operation: its `responses` get the 401
def refusable.at(responses: Bool, value: Value.Json) -> Value.Json:
  match responses:
    case True{}:
      answers(value)
    case False{}:
      value

# the members of an operation, the answers with the 401
def refusable(
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(+name, value), more}:
      (name, refusable.at(String.eq(name, "responses"), value))
        <> refusable(more)

# an operation that says who may ask is left as it is
def secured.at(
  told: Bool,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match told:
    case True{}:
      members
    case False{}:
      appended(refusable(members), "security", requirement())

# the members of an operation that needs the token
def secured(
  +members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  secured.at(has("security", members), members)

# an operation that needs the token
def operation(+value: Value.Json) -> Value.Json:
  match value:
    case Value.JObj{pairs}:
      object(secured(Json.members(Value.JObj{pairs})))
    case _:
      value

# --- paths ---

# the members of a path item that are operations (OpenAPI 3.1 §4.8.9)
def methods() -> List<&2, String>:
  ["get", "put", "post", "delete", "options", "head", "patch", "trace"]

# a member of a path item
def method.at(is_method: Bool, value: Value.Json) -> Value.Json:
  match is_method:
    case True{}:
      operation(value)
    case False{}:
      value

# the members of a path item that needs the token
def item.members(
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(+name, value), more}:
      (name, method.at(among(name, methods()), value)) <> item.members(more)

# a path item that needs the token
def item(+value: Value.Json) -> Value.Json:
  match value:
    case Value.JObj{pairs}:
      object(item.members(Json.members(Value.JObj{pairs})))
    case _:
      value

# a path item: that of an open path is left as it is
def path.at(free: Bool, value: Value.Json) -> Value.Json:
  match free:
    case True{}:
      value
    case False{}:
      item(value)

# the members of `paths`
def paths(
  +open: List<&2, String>,
  members: List<&2, Value.Member()>
) -> List<&2, Value.Member()>:
  match members:
    case Nil{}:
      Nil{}
    case Con{(+path, value), more}:
      (path, path.at(said_open(open, path), value)) <> paths(open, more)

# --- the document ---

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
  +open: List<&2, String>,
  paths_at: Value.Json,
  members: List<&2, Value.Member()>
) -> Maybe<&2, Value.Json>:
  match components:
    case Some{value}:
      Some{object(put("components", value,
        put("paths", object(paths(open, Json.members(paths_at))), members)))}
    case None{}:
      None{}

# a document that has `paths` as an object
def with_paths(
  found: Maybe<&2, Value.Json>,
  +open: List<&2, String>,
  +members: List<&2, Value.Member()>
) -> Maybe<&2, Value.Json>:
  match found:
    case Some{Value.JObj{pairs}}:
      made(
        components(Maybe.default(&2, Value.Json, find("components", members),
          object([]))),
        open, Value.JObj{pairs}, members)
    case _:
      None{}

# a document that says who may ask for all of it isn't understood
def document.at(
  told: Bool,
  +open: List<&2, String>,
  +members: List<&2, Value.Member()>
) -> Maybe<&2, Value.Json>:
  match told:
    case True{}:
      None{}
    case False{}:
      with_paths(find("paths", members), open, members)

# the document that asks for the token, None when this one isn't understood
def document(
  +open: List<&2, String>,
  +value: Value.Json
) -> Maybe<&2, Value.Json>:
  match value:
    case Value.JObj{pairs}:
      +members = Json.members(Value.JObj{pairs})
      document.at(has("security", members), open, members)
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
  +open: List<&2, String>,
  old: String
) -> String:
  match parsed:
    case Some{value}:
      printed(document(open, value), old)
    case None{}:
      old

# the body of the reply that has the document
def body(+open: List<&2, String>, +text: String) -> String:
  read(Json.parse(text), open, text)

# only a 200 has the document
def answered(
  ok: Bool,
  open: List<&2, String>,
  status: U32,
  headers: List<&2, Http.Header>,
  text: String
) -> Http.Reply:
  match ok:
    case True{}:
      Http.Reply{status, headers, body(open, text)}
    case False{}:
      Http.Reply{status, headers, text}

# the reply to a request for /openapi.json as it is sent
def shown(open: List<&2, String>, reply: Http.Reply) -> Http.Reply:
  match reply:
    case Http.Torn{why}:
      Http.Torn{why}
    case Http.Reply{+status, headers, text}:
      answered(U32.is_eq(status, 200), open, status, headers, text)
