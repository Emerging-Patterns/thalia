# What a record's value has for a name, in JSON.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import 0x2fe213fc28ca43d961ca4769e2026d80/src/shape.bend as S

# the first value, if there is one
def one(values: List<&2, Value.Json>) -> Maybe<&2, Value.Json>:
  match values:
    case Nil{}:
      None{}
    case Con{value, _}:
      Some{value}

# the JSON of the field of this name; none when there is no such field, or when
# it may be missing and is
def given(
  +shape: S.Shape,
  +name: String,
  value: S.Of(shape)
) -> Maybe<&2, Value.Json>:
  match shape value:
    case S.Row{+other, _, +presence, +of, +rest} row:
      (value, more) = row
      Bool.pick(Maybe<&2, Value.Json>, String.eq(other, name),
        one(S.write(of, S.held(presence, S.Of(of), value))),
        given(rest, name, more))
    case S.Str{} _:
      None{}
    case S.One{_} _:
      None{}
    case S.Formed{_} _:
      None{}
    case S.Whole{_, _} _:
      None{}
    case S.Signed{_, _} _:
      None{}
    case S.Dec{} _:
      None{}
    case S.Flag{} _:
      None{}
    case S.Many{_} _:
      None{}
    case S.Opt{_} _:
      None{}
    case S.Named{_, _} _:
      None{}
    case S.Obj{} _:
      None{}
    case S.Strict{_} _:
      None{}
    case S.Dict{_} _:
      None{}
    case S.Any{} _:
      None{}
    case S.End{} _:
      None{}
