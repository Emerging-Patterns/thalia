# The members of an operation, which are there or not.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0x2fe213fc28ca43d961ca4769e2026d80/src/shape.bend as S
import 0x2fe213fc28ca43d961ca4769e2026d80/src/check.bend as Check
import 0x2fe213fc28ca43d961ca4769e2026d80/src/object.bend as Object
import 0x2fe213fc28ca43d961ca4769e2026d80/src/json_schema.bend as J
import 0x2fe213fc28ca43d961ca4769e2026d80/src/facts/defs/objects.bend as Members
import 0x2fe213fc28ca43d961ca4769e2026d80/src/facts/objects.bend as Objects
import ../../src/document.bend as D

# the members of an operation after its name for programs, for texts and lists
# that are there or not
def members(
  has: Bool,
  says: String,
  params: List<&2, Value.Json>,
  fields: List<&2, S.Field>,
  responses: Value.Json
) -> List<&2, Object.Member()>:
  List.concat(&2, Object.Member(), [J.when(has, [("description", Json.str(says))]),
    D.given(params), D.body(fields), [("responses", responses)]])

# a member of another name, or none, before others is passed over
law past_id:
  for +named: Bool
  for +id: String
  for +more: List<&2, Object.Member()>
  for +name: String
  for +differ: {String.eq("operationId", name) == False{} : Bool}
  {Members.first_of(List.append(&2, Object.Member(),
      J.when(named, [("operationId", Json.str(id))]), more), name)
    == Members.first_of(more, name) : Maybe<&2, Value.Json>}

def past_id(named, id, more, name, differ):
  match named:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, String.eq("operationId", name), False{}, differ) :
        {Bool.pick(Maybe<&2, Value.Json>, _, Some{Json.str(id)},
            Members.first_of(more, name))
          == Members.first_of(more, name) : Maybe<&2, Value.Json>}
      {==}

# the group of a route, when it is named, is passed over too
law past_tag:
  for +named: Bool
  for +tag: String
  for +more: List<&2, Object.Member()>
  for +name: String
  for +differ: {String.eq("tags", name) == False{} : Bool}
  {Members.first_of(List.append(&2, Object.Member(),
      J.when(named, [("tags", Json.arr([Json.str(tag)]))]), more), name)
    == Members.first_of(more, name) : Maybe<&2, Value.Json>}

def past_tag(named, tag, more, name, differ):
  match named:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, String.eq("tags", name), False{}, differ) :
        {Bool.pick(Maybe<&2, Value.Json>, _, Some{Json.arr([Json.str(tag)])},
            Members.first_of(more, name))
          == Members.first_of(more, name) : Maybe<&2, Value.Json>}
      {==}

# so a member of another name of an operation is that of those after its group
law past_tags:
  for +tag: String
  for +more: List<&2, Object.Member()>
  for +name: String
  for +differ: {String.eq("tags", name) == False{} : Bool}
  {Check.member(Object.object(List.append(&2, Object.Member(), D.grouped(tag),
      more)), name) == Members.first_of(more, name) : Maybe<&2, Value.Json>}

def past_tags(tag, more, name, differ):
  +all = List.append(&2, Object.Member(), D.grouped(tag), more)
  Equal.trans(Maybe<&2, Value.Json>, Check.member(Object.object(all), name),
    Members.first_of(all, name), Members.first_of(more, name),
    Objects.object_first(all, name),
    past_tag(Bool.not(String.is_empty(tag)), tag, more, name, differ))
