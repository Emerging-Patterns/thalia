# proofs of laws/DocumentAsksForTheToken.bend
import Base
import ezhttp@0.54.0.0/src/http.bend as Http
import ezhttp@0.54.0.0/src/qs.bend as Qs
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../laws/DocumentAsksForTheToken.bend as Laws
import ../laws/defs/Names.bend as Names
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

def Laws.operation_secured(members, silent):
  %Equal.sym(Bool, Openapi.has("security", members), False{}, silent) :
    {Openapi.secured.at(_, members)
      == List.append(&2, Value.Member(), Openapi.refusable(members),
        [("security", Openapi.requirement())]) : List<&2, Value.Member()>}
  one_more(Openapi.refusable(members), "security", Openapi.requirement())

def Laws.operation_kept(members, told):
  %Equal.sym(Bool, Openapi.has("security", members), True{}, told) :
    {Openapi.secured.at(_, members) == members : List<&2, Value.Member()>}
  {==}

def Laws.member_kept(name, value, more, other):
  %Equal.sym(Bool, String.eq(name, "responses"), False{}, other) :
    {(name, Openapi.refusable.at(_, value)) <> Openapi.refusable(more)
      == (name, value) <> Openapi.refusable(more) : List<&2, Value.Member()>}
  {==}

def Laws.refusal_added(members, none):
  %Equal.sym(Bool, Openapi.has("401", members), False{}, none) :
    {Openapi.added(_, "401", Openapi.unauthorized(), members)
      == List.append(&2, Value.Member(), members,
        [("401", Openapi.unauthorized())]) : List<&2, Value.Member()>}
  one_more(members, "401", Openapi.unauthorized())

def Laws.refusal_kept(members, there):
  %Equal.sym(Bool, Openapi.has("401", members), True{}, there) :
    {Openapi.added(_, "401", Openapi.unauthorized(), members) == members
      : List<&2, Value.Member()>}
  {==}

def Laws.other_member_kept(open, path, name, value, more, other):
  %Equal.sym(Bool, Openapi.among(name, Openapi.methods()), False{}, other) :
    {(name, Openapi.method.at(Bool.and(_,
        Bool.not(Openapi.said_open.at(open, String.to_upper(name), path))),
        value)) <> Openapi.item.members(open, path, more)
      == (name, value) <> Openapi.item.members(open, path, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.method_secured(open, path, name, value, more, method, closed):
  %Equal.sym(Bool, Openapi.among(name, Openapi.methods()), True{}, method) :
    {(name, Openapi.method.at(Bool.and(_,
        Bool.not(Openapi.said_open.at(open, String.to_upper(name), path))),
        value)) <> Openapi.item.members(open, path, more)
      == (name, Openapi.operation(value))
        <> Openapi.item.members(open, path, more)
      : List<&2, Value.Member()>}
  %Equal.sym(Bool,
    Openapi.said_open.at(open, String.to_upper(name), path), False{},
    closed) :
    {(name, Openapi.method.at(Bool.not(_), value))
        <> Openapi.item.members(open, path, more)
      == (name, Openapi.operation(value))
        <> Openapi.item.members(open, path, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.method_kept(open, path, name, value, more, free):
  %Equal.sym(Bool,
    Openapi.said_open.at(open, String.to_upper(name), path), True{}, free) :
    {(name, Openapi.method.at(Bool.and(
        Openapi.among(name, Openapi.methods()), Bool.not(_)), value))
        <> Openapi.item.members(open, path, more)
      == (name, value) <> Openapi.item.members(open, path, more)
      : List<&2, Value.Member()>}
  %Equal.sym(Bool,
    Bool.and(Openapi.among(name, Openapi.methods()), False{}), False{},
    and_false(Openapi.among(name, Openapi.methods()))) :
    {(name, Openapi.method.at(_, value))
        <> Openapi.item.members(open, path, more)
      == (name, value) <> Openapi.item.members(open, path, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.open_path_kept(open, path, value, more, free):
  %Equal.sym(Bool, Openapi.said_open(open, path), True{}, free) :
    {(path, Openapi.path.at(_, open, path, value)) <> Openapi.paths(open, more)
      == (path, value) <> Openapi.paths(open, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.closed_path_secured(open, path, value, more, closed):
  %Equal.sym(Bool, Openapi.said_open(open, path), False{}, closed) :
    {(path, Openapi.path.at(_, open, path, value)) <> Openapi.paths(open, more)
      == (path, Openapi.item(open, path, value)) <> Openapi.paths(open, more)
      : List<&2, Value.Member()>}
  {==}

def Laws.paths_stay(open, members):
  match members:
    case Nil{}:
      {==}
    case Con{(+path, value), +more}:
      Equal.cong(List<&2, String>, List<&2, String>, xs => path <> xs,
        Names.of(Openapi.paths(open, more)), Names.of(more),
        Laws.paths_stay(open, more))

def Laws.item_members_stay(open, path, members):
  match members:
    case Nil{}:
      {==}
    case Con{(+name, value), +more}:
      Equal.cong(List<&2, String>, List<&2, String>, xs => name <> xs,
        Names.of(Openapi.item.members(open, path, more)), Names.of(more),
        Laws.item_members_stay(open, path, more))

def Laws.operation_members_stay(members):
  match members:
    case Nil{}:
      {==}
    case Con{(+name, value), +more}:
      Equal.cong(List<&2, String>, List<&2, String>, xs => name <> xs,
        Names.of(Openapi.refusable(more)), Names.of(more),
        Laws.operation_members_stay(more))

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

def Laws.told_left(open, members, told):
  %Equal.sym(Bool, Openapi.has("security", members), True{}, told) :
    {Openapi.document.at(_, open, members) == None{}
      : Maybe<&2, Value.Json>}
  {==}

# the goal of what can't be an object, and nothing to show of what can
def unless(holds: Bool, goal: Type) -> Type:
  match holds:
    case True{}:
      Unit
    case False{}:
      goal

def Laws.no_object_left(open, value, other):
  match value:
    case Value.JObj{pairs}:
      %other : unless(_, {Openapi.document(open, Value.JObj{pairs}) == None{}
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

def Laws.unread_left(open, text, unread):
  %Equal.sym(Maybe<&2, Value.Json>, Json.parse(text), None{}, unread) :
    {Openapi.read(_, open, text) == text : String}
  {==}

def Laws.other_status(open, status, headers, text, other):
  %Equal.sym(Bool, U32.is_eq(status, 200), False{}, other) :
    {Openapi.answered(_, open, status, headers, text)
      == Http.Reply{status, headers, text} : Http.Reply}
  {==}

def Laws.only_body(open, headers, text):
  {==}

def Laws.other_request(open, asked, answer, other):
  %Equal.sym(Bool, Auth.for_document(asked), False{}, other) :
    {Auth.told(_, open, answer) == answer(Unit{}) : IO(Http.Reply)}
  {==}

def Laws.document_request(open, asked, answer, wanted):
  %Equal.sym(Bool, Auth.for_document(asked), True{}, wanted) :
    {Auth.told(_, open, answer)
      == IO.bind(Http.Reply, Http.Reply, answer(Unit{}),
        reply => IO.pure(Http.Reply, Openapi.shown(open, reply)))
      : IO(Http.Reply)}
  {==}

def Laws.responses_refusing(value, more):
  {==}

def Laws.answers_object(pairs):
  {==}

def Laws.operation_object(pairs):
  {==}

def Laws.item_object(open, path, pairs):
  {==}

def Laws.silent_read(open, pairs, silent):
  %Equal.sym(Bool, Openapi.has("security", Json.members(Value.JObj{pairs})),
    False{}, silent) :
    {Openapi.document.at(_, open, Json.members(Value.JObj{pairs}))
      == Openapi.with_paths(
        Openapi.find("paths", Json.members(Value.JObj{pairs})), open,
        Json.members(Value.JObj{pairs})) : Maybe<&2, Value.Json>}
  {==}

def Laws.both_set(open, pairs, members, got, understood):
  %Equal.sym(Maybe<&2, Value.Json>, Openapi.components(Maybe.default(&2,
    Value.Json, Openapi.find("components", members), Openapi.object([]))),
    Some{got}, understood) :
    {Openapi.made(_, open, Value.JObj{pairs}, members)
      == Some{Openapi.object(Openapi.put("components", got,
        Openapi.put("paths", Openapi.object(Openapi.paths(open,
          Json.members(Value.JObj{pairs}))), members)))}
      : Maybe<&2, Value.Json>}
  {==}

def Laws.components_read(pairs):
  {==}

def Laws.components_set(got, members):
  {==}

def Laws.schemes_object(pairs):
  {==}

def Laws.made_sent(open, value, got, old, understood):
  %Equal.sym(Maybe<&2, Value.Json>, Openapi.document(open, value), Some{got},
    understood) : {Openapi.printed(_, old) == Json.print(got) : String}
  {==}

def Laws.no_paths_left(open, members):
  {==}

def Laws.odd_components_left(open, value, members):
  {==}

def Laws.no_schemes_left(members):
  {==}

def Laws.odd_paths_left(open, found, members, other):
  match found:
    case Value.JObj{pairs}:
      %other : unless(_, {Openapi.with_paths(Some{Value.JObj{pairs}}, open, members) == None{}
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

def Laws.odd_operation(value, other):
  match value:
    case Value.JObj{pairs}:
      %other : unless(_, {Openapi.operation(Value.JObj{pairs}) == Value.JObj{pairs}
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

def Laws.odd_item(open, path, value, other):
  match value:
    case Value.JObj{pairs}:
      %other : unless(_, {Openapi.item(open, path, Value.JObj{pairs}) == Value.JObj{pairs}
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
