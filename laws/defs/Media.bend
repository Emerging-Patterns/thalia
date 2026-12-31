# What a request's headers say of its body, by RFC 9110, said plainly.
import Base
import ezhttp@0.51.0.0/src/http.bend as Http
import ezhttp@0.51.0.0/src/safe.bend as Safe
import ../../src/input.bend as I

# the characters before the first `;`
def type_part(text: String) -> String:
  match text:
    case SNil{}:
      ""
    case SCon{+char, more}:
      Bool.pick(String, Char.is_eq(char, ';'), "", SCon{char, type_part(more)})

# whether a character is a space or a tab: the blanks of a field (§5.6.3)
def is_blank(+char: Char) -> Bool:
  Bool.or(Char.is_eq(char, ' '), Char.is_eq(char, '\t'))

# a text from its first character that is no blank
def from_first(text: String) -> String:
  match text:
    case SNil{}:
      ""
    case SCon{+char, +more}:
      Bool.pick(String, is_blank(char), from_first(more), SCon{char, more})

# the `type/subtype` of a media type, without the blanks around it, in small
# letters: both are matched in any (§8.3.1)
def essence(value: String) -> String:
  String.to_lower(String.reverse(from_first(String.reverse(from_first(type_part(value))))))

# `application/json`, or `application/` and a subtype that is a token of more
# than `+json` and ends in it
def is_json(+essence: String) -> Bool:
  +subtype = {String.drop(essence, 12n) : String}
  Bool.or(String.eq(essence, "application/json"),
    Bool.and(String.starts_with(essence, "application/"),
      Bool.and(String.ends_with(subtype, "+json"),
        Bool.and(Nat.is_gt(String.length(subtype), 5n), Safe.tchars(subtype)))))

# what each field named Content-Type, in any letters, says
def types(headers: List<&2, Http.Header>) -> List<&2, String>:
  match headers:
    case Nil{}:
      Nil{}
    case Con{Http.H{name, value}, +more}:
      Bool.pick(List<&2, String>, String.eq(String.to_lower(name), "content-type"),
        essence(value) <> types(more), types(more))

# whether each of these is that one
def all_are(+one: String, others: List<&2, String>) -> Bool:
  match others:
    case Nil{}:
      True{}
    case Con{other, more}:
      Bool.and(String.eq(other, one), all_are(one, more))

# whether these name one media type, which is JSON's
def names_json(found: List<&2, String>) -> Bool:
  match found:
    case Nil{}:
      False{}
    case Con{+first, more}:
      Bool.and(is_json(first), all_are(first, more))

# whether headers say that the body is JSON
def labelled(headers: List<&2, Http.Header>) -> Bool:
  names_json(types(headers))

# whether a route has an input in the body
def takes_body(inputs: List<&2, I.Input>) -> Bool:
  match inputs:
    case Nil{}:
      False{}
    case Con{I.Input{I.Body{}, _}, _}:
      True{}
    case Con{_, more}:
      takes_body(more)

# whether a request is to be refused for its body's type: the route takes a
# body, it has one, and nothing says that it is JSON
def refused(
  inputs: List<&2, I.Input>,
  len: U32,
  headers: List<&2, Http.Header>
) -> Bool:
  Bool.and(takes_body(inputs),
    Bool.and(Bool.not(U32.is_zero(len)), Bool.not(labelled(headers))))
