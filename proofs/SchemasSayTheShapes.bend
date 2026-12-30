# proofs of laws/SchemasSayTheShapes.bend
import Base
import ../laws/SchemasSayTheShapes.bend as Laws

def Laws.names_said(_names):
  {==}

def Laws.whole_said(_low, _high):
  ({==}, {==})

def Laws.signed_said(low, high):
  match low high:
    case None{} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case Some{_} Some{_}:
      {==}

def Laws.list_said(_of):
  {==}

def Laws.nullable_said(_of):
  {==}

def Laws.named_said(_name, _of):
  {==}

def Laws.others_said(_name):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def Laws.default_said(_name, _default):
  ({==}, {==})
