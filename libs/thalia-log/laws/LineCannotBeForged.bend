# A request cannot forge a line of the log or split one. Whatever its method and
# its path hold, the line of a request is one line of visible ASCII with exactly
# three blanks, which are between its four fields: the method, the path, the
# status and the time. Every character of a field that isn't visible ASCII, a
# newline, an ESC or a blank among them, is written escaped, and so is the
# backslash, so what is escaped can be told from what was sent. A field without
# any of these is written as it is.
import Base
import ezhttp@0.46.0.0/src/http.bend as Http
import ../src/line.bend as Line
import ./defs/Text.bend as Text

# LAW: a line is printable ASCII: no newline, no ESC, no other control
law no_control:
  for +asked: Http.Request
  for +status: U32
  for +ms: Nat
  {Text.plain(Line.line(asked, status, ms)) == True{} : Bool}

# LAW: the blanks of a line are the three between its fields
law four_fields:
  for +asked: Http.Request
  for +status: U32
  for +ms: Nat
  {Text.blanks(Line.line(asked, status, ms)) == 3n : Nat}

# LAW: a visible character that isn't a backslash is written as it is
law visible_kept:
  for +ch: Char
  for +more: String
  for seen: {Line.visible(ch) == True{} : Bool}
  {Line.escape(SCon{ch, more}) == SCon{ch, Line.escape(more)} : String}

# LAW: any other is written after a backslash, by its number
law other_escaped:
  for +ch: Char
  for +more: String
  for unseen: {Line.visible(ch) == False{} : Bool}
  {Line.escape(SCon{ch, more})
    == Line.code(Char.to_u32(ch), Line.escape(more)) : String}
