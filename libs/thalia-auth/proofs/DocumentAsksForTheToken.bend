# proofs of laws/DocumentAsksForTheToken.bend
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../laws/DocumentAsksForTheToken.bend as Laws
import ../laws/defs/Names.bend as Names
import ../laws/defs/Offered.bend as Offered
import ../main.bend as Auth
import ../src/openapi.bend as Openapi

# one more member is the list with it appended
law one_more:
  for +members: List<&2, Value.Member()>
  for +name: String
  for +value: Value.Json
  {Openapi.appended(members, name, value)
    == List.append(&2, Value.Member(), members, [(name, value)])
    : List<&2, Value.Member()>}

def one_more(members, name, value):
  match members:
    case Nil{}:
      {==}
    case Con{+one, +more}:
      Equal.cong(List<&2, Value.Member()>, List<&2, Value.Member()>,
        xs => one <> xs, Openapi.appended(more, name, value),
        List.append(&2, Value.Member(), more, [(name, value)]),
        one_more(more, name, value))

# nothing holds against what is false
law and_false:
  for +one: Bool
  {Bool.and(one, False{}) == False{} : Bool}

def and_false(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# a path with a brace isn't plain
law brace:
  for +before: String
  for +after: String
  {Openapi.plain(before ++ SCon{'{', after}) == False{} : Bool}

def brace(before, after):
  match before:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      %Equal.sym(Bool, Openapi.plain(more ++ SCon{'{', after}), False{},
        brace(more, after)) :
        {Bool.and(Openapi.held(ch, Openapi.unencoded()), _) == False{} : Bool}
      and_false(Openapi.held(ch, Openapi.unencoded()))

def Laws.unlisted_closed(open, path, unlisted):
  %Equal.sym(Bool, Openapi.among(path, open), False{}, unlisted) :
    {Bool.and(_, Openapi.plain(path)) == False{} : Bool}
  {==}

def Laws.listed_open(open, path, listed, clear):
  %Equal.sym(Bool, Openapi.among(path, open), True{}, listed) :
    {Bool.and(_, Openapi.plain(path)) == True{} : Bool}
  %Equal.sym(Bool, Openapi.plain(path), True{}, clear) :
    {Bool.and(True{}, _) == True{} : Bool}
  {==}

def Laws.template_closed(open, before, after):
  %Equal.sym(Bool, Openapi.plain(before ++ SCon{'{', after}), False{},
    brace(before, after)) :
    {Bool.and(Openapi.among(before ++ SCon{'{', after}, open), _) == False{}
      : Bool}
  and_false(Openapi.among(before ++ SCon{'{', after}, open))

def Laws.template_method_closed(open, method, before, after):
  %Equal.sym(Bool, Openapi.plain(before ++ SCon{'{', after}), False{},
    brace(before, after)) :
    {Bool.and(Openapi.opens(open, method, before ++ SCon{'{', after}), _)
      == False{} : Bool}
  and_false(Openapi.opens(open, method, before ++ SCon{'{', after}))

# what is open, and written as it is sent, is said open
law clear_said:
  for +one: Bool
  for +two: Bool
  for +clear: {two == True{} : Bool}
  {Bool.and(one, two) == one : Bool}

def clear_said(one, two, clear):
  match one:
    case True{}:
      clear
    case False{}:
      {==}

def Laws.agrees(open, method, target, headers, body, path, same, clear):
  %Equal.sym(String, Qs.target.path(target), path, same) :
    {Openapi.said_open.at(open, method, path)
      == Openapi.opens(open, method, _) : Bool}
  clear_said(Openapi.opens(open, method, path), Openapi.plain(path), clear)

def Laws.operation_secured(shape, members, silent):
  %Equal.sym(Bool, Openapi.has("security", members), False{}, silent) :
    {Openapi.secured.at(shape, _, members)
      == List.append(&2, Value.Member(), Openapi.refusable(shape, members),
        [("security", Openapi.requirement())]) : List<&2, Value.Member()>}
  one_more(Openapi.refusable(shape, members), "security", Openapi.requirement())

def Laws.operation_kept(shape, members, told):
  %Equal.sym(Bool, Openapi.has("security", members), True{}, told) :
    {Openapi.secured.at(shape, _, members) == members : List<&2, Value.Member()>}
  {==}

def Laws.member_kept(shape, name, value, more, other):
  %Equal.sym(Bool, String.eq(name, "responses"), False{}, other) :
    {(name, Openapi.refusable.at(shape, _, value)) <> Openapi.refusable(shape, more)
      == (name, value) <> Openapi.refusable(shape, more) : List<&2, Value.Member()>}
  {==}

# the cells of members are read back reversed onto what was there
law cells_read:
  for +members: List<&2, Value.Member()>
  for +acc: List<&2, Value.Member()>
  {Value.members.go(Openapi.cells(members), acc)
    == List.reverse.go(&2, Value.Member(), members, acc)
    : List<&2, Value.Member()>}

def cells_read(members, acc):
  match members:
    case Nil{}:
      {==}
    case Con{(+name, +value), +more}:
      cells_read(more, (name, value) <> acc)

# reversed twice is as it was
law twice:
  for +members: List<&2, Value.Member()>
  for +acc: List<&2, Value.Member()>
  {List.reverse.go(&2, Value.Member(),
      List.reverse.go(&2, Value.Member(), members, acc), [])
    == List.reverse.go(&2, Value.Member(), acc, members)
    : List<&2, Value.Member()>}

def twice(members, acc):
  match members:
    case Nil{}:
      {==}
    case Con{+one, +more}:
      twice(more, one <> acc)

# the members of the object of some members are those
law members_object:
  for +members: List<&2, Value.Member()>
  {Json.members(Openapi.object(members)) == members : List<&2, Value.Member()>}

def members_object(members):
  %Equal.sym(List<&2, Value.Member()>,
    Value.members.go(Openapi.cells(members), []),
    List.reverse.go(&2, Value.Member(), members, []),
    cells_read(members, [])) :
    {List.reverse(&2, Value.Member(), _) == members : List<&2, Value.Member()>}
  twice(members, [])

# the head of the members that a name is set in, by whether it has that name
law put_found.at:
  for +hit: Bool
  for +name: String
  for +value: Value.Json
  for +one: String
  for +old: Value.Json
  for +more: List<&2, Value.Member()>
  for +same: {String.eq(one, name) == hit : Bool}
  for +next: {Openapi.find(name, Openapi.put(name, value, more))
    == Some{value} : Maybe<&2, Value.Json>}
  {Openapi.find(name, Openapi.put.at(hit, one, old, value, more,
      _u => Openapi.put(name, value, more))) == Some{value}
    : Maybe<&2, Value.Json>}

def put_found.at(hit, name, value, one, old, more, same, next):
  match hit:
    case True{}:
      %Equal.sym(Bool, String.eq(one, name), True{}, same) :
        {Openapi.find.at(_, value, _u => Openapi.find(name, more))
          == Some{value} : Maybe<&2, Value.Json>}
      {==}
    case False{}:
      %Equal.sym(Bool, String.eq(one, name), False{}, same) :
        {Openapi.find.at(_, old,
          _u => Openapi.find(name, Openapi.put(name, value, more)))
          == Some{value} : Maybe<&2, Value.Json>}
      next

# what a name is set to is found under it, when the name is its own
law put_found:
  for +name: String
  for +value: Value.Json
  for +members: List<&2, Value.Member()>
  for +own: {String.eq(name, name) == True{} : Bool}
  {Openapi.find(name, Openapi.put(name, value, members)) == Some{value}
    : Maybe<&2, Value.Json>}

def put_found(name, value, members, own):
  match members:
    case Nil{}:
      %Equal.sym(Bool, String.eq(name, name), True{}, own) :
        {Openapi.find.at(_, value, _u => None{}) == Some{value}
          : Maybe<&2, Value.Json>}
      {==}
    case Con{(+one, +old), +more}:
      put_found.at(String.eq(one, name), name, value, one, old, more, {==},
        put_found(name, value, more, own))

# what is found once a member is added at the end: the one that was there, else
# that
law end_found.at:
  for +hit: Bool
  for +name: String
  for +value: Value.Json
  for +old: Value.Json
  for +more: List<&2, Value.Member()>
  for +next: {Openapi.find(name, Openapi.appended(more, name, value))
    == Some{Maybe.default(&2, Value.Json, Openapi.find(name, more), value)}
    : Maybe<&2, Value.Json>}
  {Openapi.find.at(hit, old,
      _u => Openapi.find(name, Openapi.appended(more, name, value)))
    == Some{Maybe.default(&2, Value.Json,
      Openapi.find.at(hit, old, _u => Openapi.find(name, more)), value)}
    : Maybe<&2, Value.Json>}

def end_found.at(hit, name, value, old, more, next):
  match hit:
    case True{}:
      {==}
    case False{}:
      next

law end_found:
  for +name: String
  for +value: Value.Json
  for +members: List<&2, Value.Member()>
  for +own: {String.eq(name, name) == True{} : Bool}
  {Openapi.find(name, Openapi.appended(members, name, value))
    == Some{Maybe.default(&2, Value.Json, Openapi.find(name, members), value)}
    : Maybe<&2, Value.Json>}

def end_found(name, value, members, own):
  match members:
    case Nil{}:
      %Equal.sym(Bool, String.eq(name, name), True{}, own) :
        {Openapi.find.at(_, value, _u => None{}) == Some{value}
          : Maybe<&2, Value.Json>}
      {==}
    case Con{(+one, +old), +more}:
      end_found.at(String.eq(one, name), name, value, old, more,
        end_found(name, value, more, own))

# the member of an object made of some members, one of them set, is that
law set_read:
  for +name: String
  for +value: Value.Json
  for +members: List<&2, Value.Member()>
  for +own: {String.eq(name, name) == True{} : Bool}
  {Offered.member(name, Openapi.object(Openapi.put(name, value, members)))
    == Some{value} : Maybe<&2, Value.Json>}

def set_read(name, value, members, own):
  %Equal.sym(List<&2, Value.Member()>,
    Json.members(Openapi.object(Openapi.put(name, value, members))),
    Openapi.put(name, value, members),
    members_object(Openapi.put(name, value, members))) :
    {Openapi.find(name, _) == Some{value} : Maybe<&2, Value.Json>}
  put_found(name, value, members, own)

def Laws.joined_schema(shape, answer, content, media, old, body, json, shaped):
  +in_answer = Json.members(Value.JObj{answer})
  +in_content = Json.members(Value.JObj{content})
  +in_media = Json.members(Value.JObj{media})
  +with_media = Openapi.object(Openapi.put("schema", Openapi.either(shape, old),
    in_media))
  +with_content = Openapi.object(Openapi.put("application/json", with_media,
    in_content))
  %Equal.sym(Maybe<&2, Value.Json>, Openapi.find("content", in_answer),
    Some{Value.JObj{content}}, body) :
    {Offered.schema(Openapi.object(Openapi.response.at(shape, _, in_answer)))
      == Some{Openapi.either(shape, old)} : Maybe<&2, Value.Json>}
  %Equal.sym(Maybe<&2, Value.Json>,
    Openapi.find("application/json", in_content), Some{Value.JObj{media}},
    json) :
    {Offered.schema(Openapi.object(Openapi.put("content",
        Openapi.object(Openapi.content.at(shape, _, in_content)), in_answer)))
      == Some{Openapi.either(shape, old)} : Maybe<&2, Value.Json>}
  %Equal.sym(Maybe<&2, Value.Json>, Openapi.find("schema", in_media),
    Some{old}, shaped) :
    {Offered.schema(Openapi.object(Openapi.put("content",
        Openapi.object(Openapi.put("application/json",
          Openapi.object(Openapi.media.at(shape, _, in_media)), in_content)),
        in_answer)))
      == Some{Openapi.either(shape, old)} : Maybe<&2, Value.Json>}
  %Equal.sym(Maybe<&2, Value.Json>,
    Offered.member("content", Openapi.object(Openapi.put("content",
      with_content, in_answer))), Some{with_content},
    set_read("content", with_content, in_answer, {==})) :
    {Offered.inside("schema", Offered.inside("application/json", _))
      == Some{Openapi.either(shape, old)} : Maybe<&2, Value.Json>}
  %Equal.sym(Maybe<&2, Value.Json>,
    Offered.member("application/json", with_content), Some{with_media},
    set_read("application/json", with_media, in_content, {==})) :
    {Offered.inside("schema", _) == Some{Openapi.either(shape, old)}
      : Maybe<&2, Value.Json>}
  set_read("schema", Openapi.either(shape, old), in_media, {==})

def Laws.json_added(shape, answer, content, body, none):
  +in_answer = Json.members(Value.JObj{answer})
  +in_content = Json.members(Value.JObj{content})
  +said = Json.obj([("schema", shape)])
  +added = Openapi.appended(in_content, "application/json", said)
  +with_content = Openapi.object(added)
  %Equal.sym(Maybe<&2, Value.Json>, Openapi.find("content", in_answer),
    Some{Value.JObj{content}}, body) :
    {Offered.schema(Openapi.object(Openapi.response.at(shape, _, in_answer)))
      == Some{shape} : Maybe<&2, Value.Json>}
  %Equal.sym(Maybe<&2, Value.Json>,
    Openapi.find("application/json", in_content), None{}, none) :
    {Offered.schema(Openapi.object(Openapi.put("content",
        Openapi.object(Openapi.content.at(shape, _, in_content)), in_answer)))
      == Some{shape} : Maybe<&2, Value.Json>}
  %Equal.sym(Maybe<&2, Value.Json>,
    Offered.member("content", Openapi.object(Openapi.put("content",
      with_content, in_answer))), Some{with_content},
    set_read("content", with_content, in_answer, {==})) :
    {Offered.inside("schema", Offered.inside("application/json", _))
      == Some{shape} : Maybe<&2, Value.Json>}
  %Equal.sym(List<&2, Value.Member()>, Json.members(with_content), added,
    members_object(added)) :
    {Offered.inside("schema", Openapi.find("application/json", _))
      == Some{shape} : Maybe<&2, Value.Json>}
  %Equal.sym(Maybe<&2, Value.Json>,
    Openapi.find("application/json", added),
    Some{Maybe.default(&2, Value.Json,
      Openapi.find("application/json", in_content), said)},
    end_found("application/json", said, in_content, {==})) :
    {Offered.inside("schema", _) == Some{shape}
      : Maybe<&2, Value.Json>}
  %Equal.sym(Maybe<&2, Value.Json>,
    Openapi.find("application/json", in_content), None{}, none) :
    {Offered.inside("schema", Some{Maybe.default(&2, Value.Json, _, said)})
      == Some{shape} : Maybe<&2, Value.Json>}
  {==}

def Laws.refusal_added(shape, members, none):
  %Equal.sym(Maybe<&2, Value.Json>, Openapi.find("401", members), None{},
    none) :
    {Openapi.refusing.at(shape, _, members)
      == List.append(&2, Value.Member(), members,
        [("401", Openapi.unauthorized(shape))]) : List<&2, Value.Member()>}
  one_more(members, "401", Openapi.unauthorized(shape))

def Laws.refusal_joined(shape, members, old, there):
  %Equal.sym(Maybe<&2, Value.Json>, Openapi.find("401", members), Some{old},
    there) :
    {Openapi.refusing.at(shape, _, members)
      == Openapi.put("401", Openapi.response(shape, old), members)
      : List<&2, Value.Member()>}
  {==}

def Laws.either_offers(shape, old):
  {==}

def Laws.silent_body(shape, members):
  {==}

def Laws.unshaped_body(shape, members):
  {==}

def Laws.other_member_kept(shape, open, path, name, value, more, other):
  %Equal.sym(Bool, Openapi.among(name, Openapi.methods()), False{}, other) :
    {(name, Openapi.method.at(shape, Bool.and(_,
        Bool.not(Openapi.said_open.at(open, String.to_upper(name), path))),
        value)) <> Openapi.item.members(shape, open, path, more)
      == (name, value) <> Openapi.item.members(shape, open, path, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.method_secured(shape, open, path, name, value, more, method, closed):
  %Equal.sym(Bool, Openapi.among(name, Openapi.methods()), True{}, method) :
    {(name, Openapi.method.at(shape, Bool.and(_,
        Bool.not(Openapi.said_open.at(open, String.to_upper(name), path))),
        value)) <> Openapi.item.members(shape, open, path, more)
      == (name, Openapi.operation(shape, value))
        <> Openapi.item.members(shape, open, path, more)
      : List<&2, Value.Member()>}
  %Equal.sym(Bool,
    Openapi.said_open.at(open, String.to_upper(name), path), False{},
    closed) :
    {(name, Openapi.method.at(shape, Bool.not(_), value))
        <> Openapi.item.members(shape, open, path, more)
      == (name, Openapi.operation(shape, value))
        <> Openapi.item.members(shape, open, path, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.method_kept(shape, open, path, name, value, more, free):
  %Equal.sym(Bool,
    Openapi.said_open.at(open, String.to_upper(name), path), True{}, free) :
    {(name, Openapi.method.at(shape, Bool.and(
        Openapi.among(name, Openapi.methods()), Bool.not(_)), value))
        <> Openapi.item.members(shape, open, path, more)
      == (name, value) <> Openapi.item.members(shape, open, path, more)
      : List<&2, Value.Member()>}
  %Equal.sym(Bool,
    Bool.and(Openapi.among(name, Openapi.methods()), False{}), False{},
    and_false(Openapi.among(name, Openapi.methods()))) :
    {(name, Openapi.method.at(shape, _, value))
        <> Openapi.item.members(shape, open, path, more)
      == (name, value) <> Openapi.item.members(shape, open, path, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.open_path_kept(shape, open, path, value, more, free):
  %Equal.sym(Bool, Openapi.said_open(open, path), True{}, free) :
    {(path, Openapi.path.at(shape, _, open, path, value)) <> Openapi.paths(shape, open, more)
      == (path, value) <> Openapi.paths(shape, open, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.closed_path_secured(shape, open, path, value, more, closed):
  %Equal.sym(Bool, Openapi.said_open(open, path), False{}, closed) :
    {(path, Openapi.path.at(shape, _, open, path, value)) <> Openapi.paths(shape, open, more)
      == (path, Openapi.item(shape, open, path, value)) <> Openapi.paths(shape, open, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.paths_stay(shape, open, members):
  match members:
    case Nil{}:
      {==}
    case Con{(+path, value), +more}:
      Equal.cong(List<&2, String>, List<&2, String>, xs => path <> xs,
        Names.of(Openapi.paths(shape, open, more)), Names.of(more),
        Laws.paths_stay(shape, open, more))

def Laws.item_members_stay(shape, open, path, members):
  match members:
    case Nil{}:
      {==}
    case Con{(+name, value), +more}:
      Equal.cong(List<&2, String>, List<&2, String>, xs => name <> xs,
        Names.of(Openapi.item.members(shape, open, path, more)), Names.of(more),
        Laws.item_members_stay(shape, open, path, more))

def Laws.operation_members_stay(shape, members):
  match members:
    case Nil{}:
      {==}
    case Con{(+name, value), +more}:
      Equal.cong(List<&2, String>, List<&2, String>, xs => name <> xs,
        Names.of(Openapi.refusable(shape, more)), Names.of(more),
        Laws.operation_members_stay(shape, more))

def Laws.scheme_added(members, none):
  %Equal.sym(Bool, Openapi.has(Openapi.scheme_name(), members), False{},
    none) :
    {Openapi.schemes.at(_, members)
      == Some{Openapi.object(List.append(&2, Value.Member(), members,
        [(Openapi.scheme_name(), Openapi.scheme())]))}
      : Maybe<&2, Value.Json>}
  Equal.cong(List<&2, Value.Member()>, Maybe<&2, Value.Json>,
    xs => Some{Openapi.object(xs)},
    Openapi.appended(members, Openapi.scheme_name(), Openapi.scheme()),
    List.append(&2, Value.Member(), members,
      [(Openapi.scheme_name(), Openapi.scheme())]),
    one_more(members, Openapi.scheme_name(), Openapi.scheme()))

def Laws.scheme_taken(members, there):
  %Equal.sym(Bool, Openapi.has(Openapi.scheme_name(), members), True{},
    there) :
    {Openapi.schemes.at(_, members) == None{} : Maybe<&2, Value.Json>}
  {==}

def Laws.set_passes(name, value, one, old, more, other):
  %Equal.sym(Bool, String.eq(one, name), False{}, other) :
    {Openapi.put.at(_, one, old, value, more,
      _u => Openapi.put(name, value, more))
      == (one, old) <> Openapi.put(name, value, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.set_in_place(name, value, one, old, more, same):
  %Equal.sym(Bool, String.eq(one, name), True{}, same) :
    {Openapi.put.at(_, one, old, value, more,
      _u => Openapi.put(name, value, more)) == (one, value) <> more
      : List<&2, Value.Member()>}
  {==}

def Laws.told_left(walk, members, told):
  %Equal.sym(Bool, Openapi.has("security", members), True{}, told) :
    {Openapi.document.at(_, walk, members) == None{}
      : Maybe<&2, Value.Json>}
  {==}

# the goal of what can't be an object, and nothing to show of what can
def unless(holds: Bool, goal: Type) -> Type:
  match holds:
    case True{}:
      Unit
    case False{}:
      goal

def Laws.no_object_left(walk, value, other):
  match value:
    case Value.JObj{pairs}:
      %other : unless(_, {Openapi.document(walk, Value.JObj{pairs}) == None{}
        : Maybe<&2, Value.Json>})
      Unit{}
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

def Laws.left_as_sent(old):
  {==}

def Laws.unread_left(walk, text, unread):
  %Equal.sym(Maybe<&2, Value.Json>, Json.parse(text), None{}, unread) :
    {Openapi.read(_, walk, text) == text : String}
  {==}

def Laws.other_status(walk, status, headers, text, other):
  %Equal.sym(Bool, U32.is_eq(status, 200), False{}, other) :
    {Openapi.answered(_, walk, status, headers, text)
      == Http.Reply{status, headers, text} : Http.Reply}
  {==}

def Laws.only_body(walk, headers, text):
  {==}

def Laws.other_request(open, asked, answer, other):
  %Equal.sym(Bool, Auth.for_document(asked), False{}, other) :
    {Auth.told(_, members => Openapi.paths(Openapi.refusal(), open, members), answer)
      == answer(Unit{}) : IO(Http.Reply)}
  {==}

def Laws.document_request(open, asked, answer, wanted):
  %Equal.sym(Bool, Auth.for_document(asked), True{}, wanted) :
    {Auth.told(_, members => Openapi.paths(Openapi.refusal(), open, members), answer)
      == IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
        reply => IO.pure(Http.Reply, Openapi.shown(members => Openapi.paths(Openapi.refusal(), open, members), reply)))
      : IO(Http.Reply)}
  {==}

def Laws.responses_refusing(shape, value, more):
  {==}

def Laws.answers_object(shape, pairs):
  {==}

def Laws.operation_object(shape, pairs):
  {==}

def Laws.item_object(shape, open, path, pairs):
  {==}

def Laws.silent_read(walk, pairs, silent):
  %Equal.sym(Bool, Openapi.has("security", Json.members(Value.JObj{pairs})),
    False{}, silent) :
    {Openapi.document.at(_, walk, Json.members(Value.JObj{pairs}))
      == Openapi.with_paths(
        Openapi.find("paths", Json.members(Value.JObj{pairs})), walk,
        Json.members(Value.JObj{pairs})) : Maybe<&2, Value.Json>}
  {==}

def Laws.both_set(walk, pairs, members, got, understood):
  %Equal.sym(Maybe<&2, Value.Json>, Openapi.components(Maybe.default(&2,
    Value.Json, Openapi.find("components", members), Openapi.object([]))),
    Some{got}, understood) :
    {Openapi.made(_, walk, Value.JObj{pairs}, members)
      == Some{Openapi.object(Openapi.put("components", got,
        Openapi.put("paths", Openapi.object(walk(
          Json.members(Value.JObj{pairs}))), members)))}
      : Maybe<&2, Value.Json>}
  {==}

def Laws.components_read(pairs):
  {==}

def Laws.components_set(got, members):
  {==}

def Laws.schemes_object(pairs):
  {==}

def Laws.made_sent(walk, value, got, old, understood):
  %Equal.sym(Maybe<&2, Value.Json>, Openapi.document(walk, value), Some{got},
    understood) : {Openapi.printed(_, old) == Json.print(got) : String}
  {==}

def Laws.no_paths_left(walk, members):
  {==}

def Laws.odd_components_left(walk, value, members):
  {==}

def Laws.no_schemes_left(members):
  {==}

def Laws.odd_paths_left(walk, found, members, other):
  match found:
    case Value.JObj{pairs}:
      %other : unless(_, {Openapi.with_paths(Some{Value.JObj{pairs}}, walk, members)
        == None{}
        : Maybe<&2, Value.Json>})
      Unit{}
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

def Laws.odd_components(value, other):
  match value:
    case Value.JObj{pairs}:
      %other : unless(_, {Openapi.components(Value.JObj{pairs}) == None{}
        : Maybe<&2, Value.Json>})
      Unit{}
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

def Laws.odd_schemes(value, other):
  match value:
    case Value.JObj{pairs}:
      %other : unless(_, {Openapi.schemes(Value.JObj{pairs}) == None{}
        : Maybe<&2, Value.Json>})
      Unit{}
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

def Laws.odd_operation(shape, value, other):
  match value:
    case Value.JObj{pairs}:
      %other : unless(_, {Openapi.operation(shape, Value.JObj{pairs}) == Value.JObj{pairs}
        : Value.Json})
      Unit{}
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

def Laws.odd_item(shape, open, path, value, other):
  match value:
    case Value.JObj{pairs}:
      %other : unless(_, {Openapi.item(shape, open, path, Value.JObj{pairs}) == Value.JObj{pairs}
        : Value.Json})
      Unit{}
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}
