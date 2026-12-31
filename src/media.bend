# Whether a request says that its body is JSON. A browser lets a page of any
# site send another address a body of `text/plain`, of a form's type or of no
# type at all, without asking first. A type of JSON it asks about, so only such
# a body is read (laws/OnlyJsonBodiesAreRead.bend).
import Base
import ezhttp@0.60.0.0/src/http.bend as Http
import ezhttp@0.60.0.0/src/safe.bend as Safe

# whether a character is blank space in a field (RFC 9110 §5.6.3)
def blank(+char: Char) -> Bool:
  Bool.or(Char.is_eq(char, ' '), Char.is_eq(char, '\t'))

# a text from its first character that is no blank
def lead.on(is_blank: Bool, text: String, rest: Unit -> String) -> String:
  match is_blank:
    case True{}:
      rest(Unit{})
    case False{}:
      text

# a text without the blanks at its start
def lead(text: String) -> String:
  match text:
    case SNil{}:
      ""
    case SCon{+char, +more}:
      lead.on(blank(char), SCon{char, more}, _u => lead(more))

# the characters before the first `;`, given whether this one is it
def before.on(is_end: Bool, char: Char, rest: Unit -> String) -> String:
  match is_end:
    case True{}:
      ""
    case False{}:
      SCon{char, rest(Unit{})}

# a media type without its parameters
def before(text: String) -> String:
  match text:
    case SNil{}:
      ""
    case SCon{+char, more}:
      before.on(Char.is_eq(char, ';'), char, _u => before(more))

# the type and subtype that a field's value names, in small letters, as they
# are the same in any (RFC 9110 §8.3.1)
# the type and subtype that a field's value names, in small letters, as they
# are the same in any (RFC 9110 §8.3.1). The one that is mostly sent is named
# as it stands
def essence.on(plain: Bool, value: String) -> String:
  match plain:
    case True{}:
      "application/json"
    case False{}:
      String.to_lower(String.reverse(lead(String.reverse(lead(before(value))))))

# the type and subtype a field's value names
def essence(+value: String) -> String:
  essence.on(String.eq(value, "application/json"), value)
# whether a subtype ends in `+json`, has something before that and is a token
def suffixed(+subtype: String) -> Bool:
  Bool.and(String.ends_with(subtype, "+json"),
    Bool.and(Nat.is_gt(String.length(subtype), 5n), Safe.tchars(subtype)))

# whether that is `application/json` or an `application/..+json`
def json(+essence: String) -> Bool:
  Bool.or(String.eq(essence, "application/json"),
    Bool.and(String.starts_with(essence, "application/"),
      suffixed(String.drop(essence, 12n))))

# a character before the name of what was found
def named.put(char: Char, found: String & Bool) -> String & Bool:
  (rest, is_it) = found
  (SCon{char, rest}, is_it)

# a character before the name, and whether it too was the one wanted
def named.step(same: Bool, char: Char, found: String & Bool) -> String & Bool:
  (rest, is_it) = found
  (SCon{char, rest}, Bool.and(same, is_it))

# whether a name is this one in any letters, and the name as it was: it is
# handed back, so that the headers don't have to be shared
def named(name: String, want: String) -> String & Bool:
  match name want:
    case SNil{} SNil{}:
      ("", True{})
    case SCon{+char, rest} SCon{wanted, more}:
      named.step(Char.is_eq(Char.to_lower(char), wanted), char, named(rest, more))
    case name _:
      (name, False{})

# headers, and what each Content-Type field of them names
def Found() -> Type:
  List<&2, Http.Header> & List<&2, String>

# a field before those found after it
def sifted.put(
  is_type: Bool,
  name: String,
  value: String,
  rest: Found()
) -> Found():
  match is_type:
    case True{}:
      (headers, types) = rest
      +value = value
      (Http.H{name, value} <> headers, essence(value) <> types)
    case False{}:
      (headers, types) = rest
      (Http.H{name, value} <> headers, types)

# the same, once the field's name was looked at
def sifted.on(found: String & Bool, value: String, rest: Found()) -> Found():
  (name, is_type) = found
  sifted.put(is_type, name, value, rest)

# the headers as they were, and what their Content-Type fields name
def sifted(headers: List<&2, Http.Header>) -> Found():
  match headers:
    case Nil{}:
      (Nil{}, Nil{})
    case Con{Http.H{name, value}, more}:
      sifted.on(named(name, "content-type"), value, sifted(more))

# whether each of these is this one
def agree(+first: String, more: List<&2, String>) -> Bool:
  match more:
    case Nil{}:
      True{}
    case Con{next, more}:
      Bool.and(String.eq(next, first), agree(first, more))

# whether there is a type, it is JSON's and any other agrees with it
def accepted(found: List<&2, String>) -> Bool:
  match found:
    case Nil{}:
      False{}
    case Con{+first, more}:
      Bool.and(json(first), agree(first, more))

# the headers, and whether their types refuse a body
def verdict(found: Found()) -> List<&2, Http.Header> & Bool:
  (headers, types) = found
  (headers, Bool.not(accepted(types)))

# whether a body is not to be read, when a route takes one. The headers are
# looked at only when there is one
def checked.on(
  empty: Bool,
  headers: List<&2, Http.Header>
) -> List<&2, Http.Header> & Bool:
  match empty:
    case True{}:
      (headers, False{})
    case False{}:
      verdict(sifted(headers))

# the headers as they were, and whether a request is refused for what its body
# says it is
def checked(
  takes: Bool,
  len: U32,
  headers: List<&2, Http.Header>
) -> List<&2, Http.Header> & Bool:
  match takes:
    case True{}:
      checked.on(U32.is_zero(len), headers)
    case False{}:
      (headers, False{})
