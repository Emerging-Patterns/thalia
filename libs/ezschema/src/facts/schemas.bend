# What the schemas of records and of the shapes in a shape say.
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import ../shape.bend as S
import ../object.bend as Object
import ../json_schema.bend as J
import ./defs/objects.bend as Objects
import ./defs/schemas.bend as Defs

# --- records ---

# one more field in the schema of a record
law field_told:
  for +refs: String
  for +presence: S.Presence
  for +name: String
  for +says: String
  for +shape: S.Shape
  for +more: List<&2, S.Field>
  {J.with.field(name, J.is_needed(presence),
    Object.extend(J.shown(S.sent(presence, shape),
      J.json_schema(refs, shape)),
      J.said(says)),
    Defs.record_of(refs, more, Value.JNil{}))
    == Defs.record_of(refs, S.Field{name, says, presence, shape} <> more,
      Value.JNil{}) : Value.Json}

# by the cases of presence
def field_told(refs, presence, name, says, shape, more):
  match presence:
    case S.Needed{}:
      {==}
    case S.Optional{}:
      {==}
    case S.Or{_}:
      {==}
    case S.Omittable{}:
      {==}

# LAW: the schema of a record has its fields as its properties, those that have
# to be there as required, and no others
law record_told:
  for +refs: String
  for +fields: List<&2, S.Field>
  {J.json_schema(refs, S.record(fields))
    == Defs.record_of(refs, fields, Value.JNil{}) : Value.Json}

# by the fields
def record_told(refs, fields):
  match fields:
    case Nil{}:
      {==}
    case Con{S.Field{+name, +says, +presence, +shape}, +more}:
      %Equal.sym(Value.Json, J.json_schema(refs, S.record(more)),
        Defs.record_of(refs, more, Value.JNil{}), record_told(refs, more)) :
        {J.with.field(name, J.is_needed(presence),
          Object.extend(J.shown(S.sent(presence, shape),
            J.json_schema(refs, shape)), J.said(says)), _)
          == Defs.record_of(refs, S.Field{name, says, presence, shape} <> more,
            Value.JNil{}) : Value.Json}
      field_told(refs, presence, name, says, shape, more)

# --- names ---

# those of members after others
law keys_after:
  for +one: List<&2, Object.Member()>
  for +two: List<&2, Object.Member()>
  {Objects.keys(List.append(&2, Object.Member(), one, two))
    == List.append(&2, String, Objects.keys(one), Objects.keys(two))
    : List<&2, String>}

# by induction on one
def keys_after(one, two):
  match one:
    case Nil{}:
      {==}
    case Con{Tuple{+name, +value}, +more}:
      Equal.cong(List<&2, String>, List<&2, String>, xx => name <> xx,
        Objects.keys(List.append(&2, Object.Member(), more, two)),
        List.append(&2, String, Objects.keys(more), Objects.keys(two)),
        keys_after(more, two))

# those of members after others, in the words of a law
law keys_both:
  for +one: List<&2, Object.Member()>
  for +two: List<&2, Object.Member()>
  for +first: List<&2, String>
  for +second: List<&2, String>
  for +h1: {Objects.keys(one) == first : List<&2, String>}
  for +h2: {Objects.keys(two) == second : List<&2, String>}
  {Objects.keys(List.append(&2, Object.Member(), one, two))
    == List.append(&2, String, first, second) : List<&2, String>}

# from keys_after
def keys_both(one, two, first, second, h1, h2):
  %h1 : {Objects.keys(List.append(&2, Object.Member(), one, two))
    == List.append(&2, String, _, second) : List<&2, String>}
  %h2 : {Objects.keys(List.append(&2, Object.Member(), one, two))
    == List.append(&2, String, Objects.keys(one), _) : List<&2, String>}
  keys_after(one, two)

# LAW: the shapes by name in a shape are all there, each by its name
law named_keys:
  for +refs: String
  for +shape: S.Shape
  {Objects.keys(J.named(refs, shape)) == Defs.names_in(shape) : List<&2, String>}

# by induction on shape
def named_keys(refs, shape):
  match shape:
    case S.Many{+of}:
      named_keys(refs, of)
    case S.Opt{+of}:
      named_keys(refs, of)
    case S.Named{+name, +of}:
      Equal.cong(List<&2, String>, List<&2, String>, xx => name <> xx,
        Objects.keys(J.named(refs, of)), Defs.names_in(of), named_keys(refs, of))
    case S.Strict{+of}:
      named_keys(refs, of)
    case S.Dict{+of}:
      named_keys(refs, of)
    case S.Row{_, _, _, +of, +rest}:
      keys_both(J.named(refs, of), J.named(refs, rest), Defs.names_in(of),
        Defs.names_in(rest), named_keys(refs, of), named_keys(refs, rest))
    case S.Str{}:
      {==}
    case S.One{_}:
      {==}
    case S.Formed{_}:
      {==}
    case S.Whole{_, _}:
      {==}
    case S.Signed{_, _}:
      {==}
    case S.Dec{}:
      {==}
    case S.Flag{}:
      {==}
    case S.Obj{}:
      {==}
    case S.Any{}:
      {==}
    case S.End{}:
      {==}
