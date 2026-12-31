# What a text is free of.
import Base

# whether a text has no such character
def free(text: String, +char: Char) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{first, more}:
      Bool.and(Bool.not(Char.is_eq(first, char)), free(more, char))
