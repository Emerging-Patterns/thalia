# The folder a page's files are loaded from is the app's to give. It is written
# into the page and into the page's policy, and ends neither: in an attribute
# of the page it holds no quote and no angle bracket, and as a source of the
# policy it holds no semicolon, comma or space.
#
# Trusted, not proved: that an HTML attribute in double quotes ends at none but
# a double quote, and a source of a policy at none but these three.
import Base
import ../main.bend as Docs

# whether a text holds none of `"`, `'`, `<` and `>`
def unquoted(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{+ch, more}:
      Bool.and(
        Bool.not(Bool.or(Char.is_eq('"', ch),
          Bool.or(Char.is_eq('\'', ch),
            Bool.or(Char.is_eq('<', ch), Char.is_eq('>', ch))))),
        unquoted(more))

# whether a text holds none of `;`, `,` and the space
def unbroken(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{+ch, more}:
      Bool.and(
        Bool.not(Bool.or(Char.is_eq(';', ch),
          Bool.or(Char.is_eq(',', ch), Char.is_eq(' ', ch)))),
        unbroken(more))

# LAW: a text written into an attribute holds no quote and no angle bracket
law an_attribute_is_not_left:
  for +text: String
  {unquoted(Docs.escaped(text)) == True{} : Bool}

# LAW: an address written into the policy holds no semicolon, comma or space
law a_source_is_not_left:
  for +text: String
  {unbroken(Docs.sourced(text)) == True{} : Bool}
