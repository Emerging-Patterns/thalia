# What a line of the log is looked at for.
import Base

# whether a character is printable ASCII, the blank among them: 32 to 126
def printable(ch: Char) -> Bool:
  match ch:
    case Chr{+cp}:
      Bool.and(U32.is_lt(31, cp), U32.is_lt(cp, 127))

# whether every character of a text is printable ASCII
def plain(txt: String) -> Bool:
  match txt:
    case SNil{}:
      True{}
    case SCon{ch, more}:
      Bool.and(printable(ch), plain(more))

# one more, when the character is a blank
def counted(hit: Bool, rest: Nat) -> Nat:
  match hit:
    case True{}:
      1n+rest
    case False{}:
      rest

# how many blanks a text has
def blanks(txt: String) -> Nat:
  match txt:
    case SNil{}:
      0n
    case SCon{ch, more}:
      counted(Char.is_eq(ch, ' '), blanks(more))
