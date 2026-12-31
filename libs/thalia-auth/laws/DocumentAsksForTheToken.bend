# With `documented`, /openapi.json says that a token is needed. Of a document
# it understands, `components.securitySchemes` gets `HTTPBearer`, and every
# operation that isn't said open gets `security` for it and, in its
# `responses`, a 401. One that has a 401 already, as a route's need or a
# declared refusal gives, keeps it and its description, and the schema of its
# JSON becomes `anyOf` what it was and the plugin's refusal: so it admits the
# plugin's own reply and all that it admitted before. An operation is said open when `bearer`
# opens its method and path (laws/OpenEntryNamesItsMethod.bend: the two ask one
# function) and the path is written only with characters that a client sends as
# they are: a template such as `/users/{id}` needs a token even when a path that
# it covers, or the template itself, is listed, as some request for it needs
# one. The method of an operation is its key in capitals.
# What is said of an open path holds for the path as the document has it: the
# same path written another way, with `%`, needs a token
# (laws/OnlyGoodTokensGoOn.bend).
#
# Nothing that was there is taken out or moved, and only that schema is changed,
# by being wrapped: what is added is added at the end of the object that gets
# it. A document is left as it is, to the
# last byte, when it isn't JSON, isn't an object, has no object `paths`, says
# `security` for all of it, or has `components` or `securitySchemes` that is no
# object or has `HTTPBearer` already; so is an operation that has `security`,
# and a path item or an operation that is no object. No other reply is touched:
# not that to another path, nor one that isn't 200.
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../main.bend as Auth
import ../src/openapi.bend as Openapi
import ./defs/Names.bend as Names
import ./defs/Offered.bend as Offered

# --- which paths are said open ---

# LAW: one that isn't listed isn't
law unlisted_closed:
  for +open: List<&2, String>
  for +path: String
  for +unlisted: {Openapi.among(path, open) == False{} : Bool}
  {Openapi.said_open(open, path) == False{} : Bool}

# LAW: a listed one that is sent as it is written is
law listed_open:
  for +open: List<&2, String>
  for +path: String
  for +listed: {Openapi.among(path, open) == True{} : Bool}
  for +clear: {Openapi.plain(path) == True{} : Bool}
  {Openapi.said_open(open, path) == True{} : Bool}

# LAW: a template never is, whatever is listed
law template_closed:
  for +open: List<&2, String>
  for +before: String
  for +after: String
  {Openapi.said_open(open, before ++ SCon{'{', after}) == False{} : Bool}

# LAW: nor is any one operation of it
law template_method_closed:
  for +open: List<&2, String>
  for +method: String
  for +before: String
  for +after: String
  {Openapi.said_open.at(open, method, before ++ SCon{'{', after}) == False{}
    : Bool}

# LAW: of a path that a client sends as it is written, the document says of an
# operation what the plugin does with a request for it
law agrees:
  for +open: List<&2, String>
  for +method: String
  for +target: String
  for headers: List<&2, Http.Header>
  for body: String
  for +path: String
  for +same: {Qs.target.path(target) == path : String}
  for +clear: {Openapi.plain(path) == True{} : Bool}
  {Openapi.said_open.at(open, method, path)
    == Auth.opened(open, Http.Request{method, target, headers, body}) : Bool}

# --- what is added, from the operation up ---

# LAW: an operation that says nothing of who may ask keeps its members, its
# answers with the 401, and gets `security` after them
law operation_secured:
  for +shape: Value.Json
  for +members: List<&2, Value.Member()>
  for +silent: {Openapi.has("security", members) == False{} : Bool}
  {Openapi.secured(shape, members)
    == List.append(&2, Value.Member(), Openapi.refusable(shape, members),
      [("security", Openapi.requirement())]) : List<&2, Value.Member()>}

# LAW: one that says it is as it was
law operation_kept:
  for +shape: Value.Json
  for +members: List<&2, Value.Member()>
  for +told: {Openapi.has("security", members) == True{} : Bool}
  {Openapi.secured(shape, members) == members : List<&2, Value.Member()>}

# LAW: of an operation's members only `responses` changes
law member_kept:
  for +shape: Value.Json
  for +name: String
  for value: Value.Json
  for +more: List<&2, Value.Member()>
  for +other: {String.eq(name, "responses") == False{} : Bool}
  {Openapi.refusable(shape, (name, value) <> more)
    == (name, value) <> Openapi.refusable(shape, more) : List<&2, Value.Member()>}

# LAW: answers that have no 401 get one, after the others
law refusal_added:
  for +shape: Value.Json
  for +members: List<&2, Value.Member()>
  for +none: {Openapi.find("401", members) == None{}
    : Maybe<&2, Value.Json>}
  {Openapi.refusing(shape, members) == List.append(&2, Value.Member(), members,
    [("401", Openapi.unauthorized(shape))]) : List<&2, Value.Member()>}

# LAW: a 401 that is there stays in its place, told of the plugin's body
law refusal_joined:
  for +shape: Value.Json
  for +members: List<&2, Value.Member()>
  for +old: Value.Json
  for +there: {Openapi.find("401", members) == Some{old}
    : Maybe<&2, Value.Json>}
  {Openapi.refusing(shape, members) == Openapi.put("401", Openapi.response(shape, old),
    members) : List<&2, Value.Member()>}

# LAW: its schema becomes one that offers what it was and the plugin's refusal
law either_offers:
  for +shape: Value.Json
  for +old: Value.Json
  {Offered.any_of(Openapi.either(shape, old))
    == [old, shape] : List<&2, Value.Json>}

# LAW: that is the schema the 401's JSON has afterwards
law joined_schema:
  for +shape: Value.Json
  for +answer: Value.Json
  for +content: Value.Json
  for +media: Value.Json
  for +old: Value.Json
  for +body: {Offered.member("content", Value.JObj{answer})
    == Some{Value.JObj{content}} : Maybe<&2, Value.Json>}
  for +json: {Offered.member("application/json", Value.JObj{content})
    == Some{Value.JObj{media}} : Maybe<&2, Value.Json>}
  for +shaped: {Offered.member("schema", Value.JObj{media}) == Some{old}
    : Maybe<&2, Value.Json>}
  {Offered.schema(Openapi.response(shape, Value.JObj{answer}))
    == Some{Openapi.either(shape, old)} : Maybe<&2, Value.Json>}

# LAW: a 401 with a body that isn't JSON gets the refusal as its JSON
law json_added:
  for +shape: Value.Json
  for +answer: Value.Json
  for +content: Value.Json
  for +body: {Offered.member("content", Value.JObj{answer})
    == Some{Value.JObj{content}} : Maybe<&2, Value.Json>}
  for +none: {Offered.member("application/json", Value.JObj{content})
    == None{} : Maybe<&2, Value.Json>}
  {Offered.schema(Openapi.response(shape, Value.JObj{answer}))
    == Some{shape} : Maybe<&2, Value.Json>}

# LAW: one that says nothing of its body admits any, and is as it was
law silent_body:
  for +shape: Value.Json
  for +members: List<&2, Value.Member()>
  {Openapi.response.at(shape, None{}, members) == members : List<&2, Value.Member()>}

# LAW: so is JSON without a schema
law unshaped_body:
  for +shape: Value.Json
  for +members: List<&2, Value.Member()>
  {Openapi.media.at(shape, None{}, members) == members : List<&2, Value.Member()>}

# LAW: of a path item's members only the operations change
law other_member_kept:
  for +shape: Value.Json
  for +open: List<&2, String>
  for +path: String
  for +name: String
  for value: Value.Json
  for +more: List<&2, Value.Member()>
  for +other: {Openapi.among(name, Openapi.methods()) == False{} : Bool}
  {Openapi.item.members(shape, open, path, (name, value) <> more)
    == (name, value) <> Openapi.item.members(shape, open, path, more)
    : List<&2, Value.Member()>}

# LAW: and every operation that isn't said open is one that needs the token
law method_secured:
  for +shape: Value.Json
  for +open: List<&2, String>
  for +path: String
  for +name: String
  for value: Value.Json
  for +more: List<&2, Value.Member()>
  for +method: {Openapi.among(name, Openapi.methods()) == True{} : Bool}
  for +closed: {Openapi.said_open.at(open, String.to_upper(name), path)
    == False{} : Bool}
  {Openapi.item.members(shape, open, path, (name, value) <> more)
    == (name, Openapi.operation(shape, value))
      <> Openapi.item.members(shape, open, path, more) : List<&2, Value.Member()>}

# LAW: one that is said open is as it was
law method_kept:
  for +shape: Value.Json
  for +open: List<&2, String>
  for +path: String
  for +name: String
  for value: Value.Json
  for +more: List<&2, Value.Member()>
  for +free: {Openapi.said_open.at(open, String.to_upper(name), path)
    == True{} : Bool}
  {Openapi.item.members(shape, open, path, (name, value) <> more)
    == (name, value) <> Openapi.item.members(shape, open, path, more)
    : List<&2, Value.Member()>}

# LAW: a path item of a path said open is as it was
law open_path_kept:
  for +shape: Value.Json
  for +open: List<&2, String>
  for +path: String
  for value: Value.Json
  for +more: List<&2, Value.Member()>
  for +free: {Openapi.said_open(open, path) == True{} : Bool}
  {Openapi.paths(shape, open, (path, value) <> more)
    == (path, value) <> Openapi.paths(shape, open, more) : List<&2, Value.Member()>}

# LAW: in that of any other, each operation is judged
law closed_path_secured:
  for +shape: Value.Json
  for +open: List<&2, String>
  for +path: String
  for value: Value.Json
  for +more: List<&2, Value.Member()>
  for +closed: {Openapi.said_open(open, path) == False{} : Bool}
  {Openapi.paths(shape, open, (path, value) <> more)
    == (path, Openapi.item(shape, open, path, value)) <> Openapi.paths(shape, open, more)
    : List<&2, Value.Member()>}

# LAW: every path stays, under its name and in its place
law paths_stay:
  for +shape: Value.Json
  for +open: List<&2, String>
  for +members: List<&2, Value.Member()>
  {Names.of(Openapi.paths(shape, open, members)) == Names.of(members)
    : List<&2, String>}

# LAW: so does every member of a path item
law item_members_stay:
  for +shape: Value.Json
  for +open: List<&2, String>
  for +path: String
  for +members: List<&2, Value.Member()>
  {Names.of(Openapi.item.members(shape, open, path, members)) == Names.of(members)
    : List<&2, String>}

# LAW: and of an operation
law operation_members_stay:
  for +shape: Value.Json
  for +members: List<&2, Value.Member()>
  {Names.of(Openapi.refusable(shape, members)) == Names.of(members)
    : List<&2, String>}

# --- the document ---

# LAW: the scheme is added after those there are
law scheme_added:
  for +members: List<&2, Value.Member()>
  for +none: {Openapi.has(Openapi.scheme_name(), members) == False{} : Bool}
  {Openapi.schemes.at(Openapi.has(Openapi.scheme_name(), members), members)
    == Some{Openapi.object(List.append(&2, Value.Member(), members,
      [(Openapi.scheme_name(), Openapi.scheme())]))} : Maybe<&2, Value.Json>}

# LAW: and not over one of its name
law scheme_taken:
  for +members: List<&2, Value.Member()>
  for +there: {Openapi.has(Openapi.scheme_name(), members) == True{} : Bool}
  {Openapi.schemes.at(Openapi.has(Openapi.scheme_name(), members), members)
    == None{} : Maybe<&2, Value.Json>}

# LAW: setting a member passes over those of other names
law set_passes:
  for +name: String
  for +value: Value.Json
  for +one: String
  for old: Value.Json
  for +more: List<&2, Value.Member()>
  for +other: {String.eq(one, name) == False{} : Bool}
  {Openapi.put(name, value, (one, old) <> more)
    == (one, old) <> Openapi.put(name, value, more)
    : List<&2, Value.Member()>}

# LAW: it changes the first of its name, in its place
law set_in_place:
  for +name: String
  for +value: Value.Json
  for +one: String
  for old: Value.Json
  for +more: List<&2, Value.Member()>
  for +same: {String.eq(one, name) == True{} : Bool}
  {Openapi.put(name, value, (one, old) <> more) == (one, value) <> more
    : List<&2, Value.Member()>}

# LAW: a document that says who may ask for all of it is left
law told_left:
  for walk: Openapi.Walk()
  for +members: List<&2, Value.Member()>
  for +told: {Openapi.has("security", members) == True{} : Bool}
  {Openapi.document.at(Openapi.has("security", members), walk, members)
    == None{} : Maybe<&2, Value.Json>}

# LAW: so is what is no object
law no_object_left:
  for walk: Openapi.Walk()
  for +value: Value.Json
  for +other: {Json.is_obj(value) == False{} : Bool}
  {Openapi.document(walk, value) == None{} : Maybe<&2, Value.Json>}

# LAW: what was left keeps its text
law left_as_sent:
  for +old: String
  {Openapi.printed(None{}, old) == old : String}

# LAW: as does a body that isn't JSON
law unread_left:
  for walk: Openapi.Walk()
  for +text: String
  for +unread: {Json.parse(text) == None{} : Maybe<&2, Value.Json>}
  {Openapi.body(walk, text) == text : String}

# --- that each step is in the next ---

# LAW: the answers of an operation are those with the 401
law responses_refusing:
  for +shape: Value.Json
  for value: Value.Json
  for +more: List<&2, Value.Member()>
  {Openapi.refusable(shape, ("responses", value) <> more)
    == ("responses", Openapi.answers(shape, value)) <> Openapi.refusable(shape, more)
    : List<&2, Value.Member()>}

# LAW: and theirs is the 401
law answers_object:
  for +shape: Value.Json
  for +pairs: Value.Json
  {Openapi.answers(shape, Value.JObj{pairs})
    == Openapi.object(Openapi.refusing(shape, Json.members(Value.JObj{pairs})))
    : Value.Json}

# LAW: an operation is secured
law operation_object:
  for +shape: Value.Json
  for +pairs: Value.Json
  {Openapi.operation(shape, Value.JObj{pairs})
    == Openapi.object(Openapi.secured(shape, Json.members(Value.JObj{pairs})))
    : Value.Json}

# LAW: so are those of a path item
law item_object:
  for +shape: Value.Json
  for +open: List<&2, String>
  for +path: String
  for +pairs: Value.Json
  {Openapi.item(shape, open, path, Value.JObj{pairs})
    == Openapi.object(Openapi.item.members(shape, open, path,
      Json.members(Value.JObj{pairs})))
    : Value.Json}

# LAW: a document that says nothing of who may ask is read for its paths
law silent_read:
  for walk: Openapi.Walk()
  for +pairs: Value.Json
  for +silent: {Openapi.has("security", Json.members(Value.JObj{pairs}))
    == False{} : Bool}
  {Openapi.document(walk, Value.JObj{pairs})
    == Openapi.with_paths(
      Openapi.find("paths", Json.members(Value.JObj{pairs})), walk,
      Json.members(Value.JObj{pairs})) : Maybe<&2, Value.Json>}

# LAW: it gets the paths and components that are told of the token, and every
# other member stays
law both_set:
  for walk: Openapi.Walk()
  for +pairs: Value.Json
  for +members: List<&2, Value.Member()>
  for +got: Value.Json
  for +understood: {Openapi.components(Maybe.default(&2, Value.Json,
    Openapi.find("components", members), Openapi.object([])))
    == Some{got} : Maybe<&2, Value.Json>}
  {Openapi.with_paths(Some{Value.JObj{pairs}}, walk, members)
    == Some{Openapi.object(Openapi.put("components", got,
      Openapi.put("paths", Openapi.object(walk(
        Json.members(Value.JObj{pairs}))), members)))}
    : Maybe<&2, Value.Json>}

# LAW: `securitySchemes` of a `components` object is read, or taken to be empty
law components_read:
  for +pairs: Value.Json
  {Openapi.components(Value.JObj{pairs})
    == Openapi.components.with(
      Openapi.schemes(Maybe.default(&2, Value.Json, Openapi.find(
        "securitySchemes", Json.members(Value.JObj{pairs})),
        Openapi.object([]))),
      Json.members(Value.JObj{pairs})) : Maybe<&2, Value.Json>}

# LAW: and set to what was made of it
law components_set:
  for +got: Value.Json
  for +members: List<&2, Value.Member()>
  {Openapi.components.with(Some{got}, members)
    == Some{Openapi.object(Openapi.put("securitySchemes", got, members))}
    : Maybe<&2, Value.Json>}

# LAW: the scheme goes to what is there
law schemes_object:
  for +pairs: Value.Json
  {Openapi.schemes(Value.JObj{pairs})
    == Openapi.schemes.at(
      Openapi.has(Openapi.scheme_name(), Json.members(Value.JObj{pairs})),
      Json.members(Value.JObj{pairs})) : Maybe<&2, Value.Json>}

# LAW: what is made of a document is what is sent
law made_sent:
  for walk: Openapi.Walk()
  for +value: Value.Json
  for +got: Value.Json
  for old: String
  for +understood: {Openapi.document(walk, value) == Some{got}
    : Maybe<&2, Value.Json>}
  {Openapi.read(Some{value}, walk, old) == Json.print(got) : String}

# LAW: a document without `paths` is left
law no_paths_left:
  for walk: Openapi.Walk()
  for +members: List<&2, Value.Member()>
  {Openapi.with_paths(None{}, walk, members) == None{}
    : Maybe<&2, Value.Json>}

# LAW: so is one whose `paths` is no object
law odd_paths_left:
  for walk: Openapi.Walk()
  for +found: Value.Json
  for +members: List<&2, Value.Member()>
  for +other: {Json.is_obj(found) == False{} : Bool}
  {Openapi.with_paths(Some{found}, walk, members) == None{}
    : Maybe<&2, Value.Json>}

# LAW: and one whose `components` isn't understood
law odd_components_left:
  for walk: Openapi.Walk()
  for value: Value.Json
  for +members: List<&2, Value.Member()>
  {Openapi.made(None{}, walk, value, members) == None{}
    : Maybe<&2, Value.Json>}

# LAW: as `components` is when it is no object
law odd_components:
  for +value: Value.Json
  for +other: {Json.is_obj(value) == False{} : Bool}
  {Openapi.components(value) == None{} : Maybe<&2, Value.Json>}

# LAW: or `securitySchemes` in it
law odd_schemes:
  for +value: Value.Json
  for +other: {Json.is_obj(value) == False{} : Bool}
  {Openapi.schemes(value) == None{} : Maybe<&2, Value.Json>}

# LAW: which leaves `components` not understood
law no_schemes_left:
  for +members: List<&2, Value.Member()>
  {Openapi.components.with(None{}, members) == None{}
    : Maybe<&2, Value.Json>}

# LAW: an operation that is no object is as it was
law odd_operation:
  for +shape: Value.Json
  for +value: Value.Json
  for +other: {Json.is_obj(value) == False{} : Bool}
  {Openapi.operation(shape, value) == value : Value.Json}

# LAW: so is a path item that is none
law odd_item:
  for +shape: Value.Json
  for +open: List<&2, String>
  for +path: String
  for +value: Value.Json
  for +other: {Json.is_obj(value) == False{} : Bool}
  {Openapi.item(shape, open, path, value) == value : Value.Json}

# --- which reply ---

# LAW: a reply that isn't 200 is handed on
law other_status:
  for walk: Openapi.Walk()
  for +status: U32
  for headers: List<&2, Http.Header>
  for text: String
  for +other: {U32.is_eq(status, 200) == False{} : Bool}
  {Openapi.shown(walk, Http.Reply{status, headers, text})
    == Http.Reply{status, headers, text} : Http.Reply}

# LAW: of a 200 only the body changes
law only_body:
  for walk: Openapi.Walk()
  for headers: List<&2, Http.Header>
  for text: String
  {Openapi.shown(walk, Http.Reply{200, headers, text})
    == Http.Reply{200, headers, Openapi.body(walk, text)} : Http.Reply}

# LAW: any other request is answered as it would be without the plugin
law other_request:
  for +open: List<&2, String>
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +other: {Auth.for_document(asked) == False{} : Bool}
  {Auth.documented(open)(asked)(answer) == answer(Unit{}) : IO(Http.Reply)}

# LAW: that for the document hands on what `shown` makes of the reply
law document_request:
  for +open: List<&2, String>
  for +asked: Http.Request
  for answer: Unit -> IO(Http.Reply)
  for +wanted: {Auth.for_document(asked) == True{} : Bool}
  {Auth.documented(open)(asked)(answer)
    == IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
      reply => IO.pure(Http.Reply,
        Openapi.shown(members => Openapi.paths(Openapi.refusal(), open, members), reply)))
    : IO(Http.Reply)}
