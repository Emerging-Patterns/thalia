# proofs of laws/SchemasSayTheShapes.bend
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../laws/SchemasSayTheShapes.bend as Laws
import ../src/shape.bend as S
import ../src/json_schema.bend as J
import ../src/object.bend as Object
import ../src/facts/schemas.bend as Schemas

def Laws.names_said(_refs, _names):
  {==}

def Laws.length_said(_refs, _low, _high):
  {==}

def Laws.date_time_said(_refs):
  {==}

def Laws.whole_said(_refs, _low, _high):
  ({==}, {==})

def Laws.signed_said(_refs, low, high):
  match low high:
    case None{} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case Some{_} Some{_}:
      {==}

def Laws.list_said(_refs, _of):
  {==}

def Laws.map_said(refs, of):
  {==}

def Laws.nullable_said(_refs, _of):
  {==}

def Laws.named_said(_refs, _name, _of):
  {==}

def Laws.others_said(_refs, _name):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def Laws.default_said(_name, _default):
  ({==}, {==})

def Laws.object_said(_refs):
  {==}

def Laws.null_once(refs, name, says, of, null):
  %Equal.sym(Bool, S.nullable(of), True{}, null) :
    {J.with.field(name, False{}, Object.extend(J.shown(Bool.pick(S.Presence, _,
        S.Needed{}, S.Optional{}), J.json_schema(refs, of)), J.said(says)),
        J.json_schema(refs, S.End{}))
      == Json.obj([("type", Json.str("object")),
        ("properties", Value.JObj{Value.JPair{name,
          Object.extend(J.json_schema(refs, of), J.said(says)),
          Value.JNil{}}}),
        ("required", Json.arr(Nil{}))]) : Value.Json}
  {==}

def Laws.null_added(refs, name, says, of, plain):
  %Equal.sym(Bool, S.nullable(of), False{}, plain) :
    {J.with.field(name, False{}, Object.extend(J.shown(Bool.pick(S.Presence, _,
        S.Needed{}, S.Optional{}), J.json_schema(refs, of)), J.said(says)),
        J.json_schema(refs, S.End{}))
      == Json.obj([("type", Json.str("object")),
        ("properties", Value.JObj{Value.JPair{name,
          Object.extend(J.or.null(J.json_schema(refs, of)), J.said(says)),
          Value.JNil{}}}),
        ("required", Json.arr(Nil{}))]) : Value.Json}
  {==}

def Laws.needed_is(_value):
  ({==}, ({==}, {==}))

def Laws.record_told(refs, fields):
  Schemas.record_told(refs, fields)

def Laws.named_there(refs, shape):
  Schemas.named_keys(refs, shape)

def Laws.named_described(_refs, _name, _of):
  {==}
