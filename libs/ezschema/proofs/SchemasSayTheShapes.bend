# proofs of laws/SchemasSayTheShapes.bend
import Base
import ../laws/SchemasSayTheShapes.bend as Laws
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

def Laws.needed_is(_value):
  ({==}, ({==}, {==}))

def Laws.record_told(refs, fields):
  Schemas.record_told(refs, fields)

def Laws.named_there(refs, shape):
  Schemas.named_keys(refs, shape)

def Laws.named_described(_refs, _name, _of):
  {==}
