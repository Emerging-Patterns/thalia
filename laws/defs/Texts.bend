# A text there may be.
import Base

# whether there is one, and it isn't empty
def some_text(value: Maybe<&2, String>) -> Bool:
  match value:
    case None{}:
      False{}
    case Some{value}:
      Bool.not(String.is_empty(value))
