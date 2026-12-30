# The bearer token in a request's headers (RFC 6750 §2.1).
import Base
import ezhttp@0.47.0.0/src/http.bend as Http

# a value before these, when it is one of them
def values.with(
  hit: Bool,
  value: String,
  more: List<&2, String>
) -> List<&2, String>:
  match hit:
    case True{}:
      value <> more
    case False{}:
      more

# the values of the header `authorization`, its name in any letters
def values(headers: List<&2, Http.Header>) -> List<&2, String>:
  match headers:
    case Nil{}:
      Nil{}
    case Con{Http.H{name, value}, more}:
      values.with(String.eq(String.to_lower(name), "authorization"), value,
        values(more))

# whether there is a blank in a text
def blank(txt: String) -> Bool:
  match txt:
    case SNil{}:
      False{}
    case SCon{+ch, more}:
      Bool.or(Bool.or(Char.is_eq(ch, ' '), Char.is_eq(ch, '\t')), blank(more))

# a text, unless it is empty or has a blank
def whole(+txt: String) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, Bool.or(String.is_empty(txt), blank(txt)),
    None{}, Some{txt})

# what is after a space, or the text from a character that is none
def unspaced.at(
  space: Bool,
  ch: Char,
  more: String,
  after: Unit -> String
) -> String:
  match space:
    case True{}:
      after(Unit{})
    case False{}:
      SCon{ch, more}

# a text without the spaces at its start: spaces only, a tab stays
def unspaced(txt: String) -> String:
  match txt:
    case SNil{}:
      SNil{}
    case SCon{+ch, +more}:
      unspaced.at(Char.is_eq(ch, ' '), ch, more, _u => unspaced(more))

# what is after the scheme and the spaces after it
def after(is_bearer: Bool, value: String) -> Maybe<&2, String>:
  match is_bearer:
    case True{}:
      whole(unspaced(String.drop(value, 7n)))
    case False{}:
      None{}

# the token of these credentials, the scheme in any letters (RFC 9110 §11.1)
def read(+value: String) -> Maybe<&2, String>:
  after(String.starts_with(String.to_lower(value), "bearer "), value)

# the token of these values: of the only one, as two may disagree
def only(values: List<&2, String>) -> Maybe<&2, String>:
  match values:
    case Con{value, Nil{}}:
      read(value)
    case _:
      None{}

# the token in these headers
def shown(headers: List<&2, Http.Header>) -> Maybe<&2, String>:
  only(values(headers))
