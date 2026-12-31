# What facts/walk.bend compares a walk with: the value that the
# reading of the parsed text gives, when it gives one and the text's object has
# no members but the record's.
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import ../../check.bend as Check
import ../../declared.bend as Declared
import ../../quick.bend as Quick
import ../../shape.bend as S

# the names left when one of them is taken
def without(+name: String, +names: List<&2, String>) -> List<&2, String>:
  match names:
    case Nil{}:
      Nil{}
    case Con{+first, more}:
      Bool.pick(List<&2, String>, String.eq(first, name), more, first <> without(name, more))  # noqa: C003

# whether these members all have one of these names, no name more than once
def only(members: Value.Json, +names: List<&2, String>) -> Bool:
  match members:
    case Value.JNil{}:
      True{}
    case Value.JPair{+name, _, more}:
      Bool.and(Declared.has(name, names), only(more, without(name, names)))
    case _:
      False{}

# whether a text's value has, when it is read as a record, no member that the
# record doesn't name, and none twice
def closed(shape: S.Shape, json: Value.Json) -> Bool:
  match shape json:
    case S.Row{name, says, presence, of, rest} Value.JObj{members}:
      only(members, Declared.names(S.Row{name, says, presence, of, rest}))
    case S.End{} Value.JObj{members}:
      only(members, [])
    case _ _:
      True{}

# the value of what was read, when it was
def good(-A: Data, read: Check.Read<A>) -> Maybe<&2, A>:
  match read:
    case Check.Good{value}:
      Some{value}
    case Check.Wrong{_}:
      None{}

# a value's reading, of one that has no member too many
def of(closed: Bool, +shape: S.Shape, way: List<&2, Value.Json>, json: Value.Json) ->  # noqa: S003
  Maybe<&2, S.Of(shape)>:
  match closed:
    case True{}:
      good(S.Of(shape), Quick.value(shape, way, json))
    case False{}:
      None{}

# what the reading of a parsed text gives
def reading(+shape: S.Shape, way: List<&2, Value.Json>, parsed: Maybe<&2, Value.Json>) ->  # noqa: S003
  Maybe<&2, S.Of(shape)>:
  match parsed:
    case Some{+json}:
      of(closed(shape, json), shape, way, json)
    case None{}:
      None{}
