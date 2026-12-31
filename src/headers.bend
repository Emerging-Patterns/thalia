# The headers a handler sets on its answer: which may be sent, and as what.
import Base
import ezhttp@0.57.0.0/src/http.bend as Http
import ezhttp@0.57.0.0/src/safe.bend as Safe

# a header of an answer: its name and its value
def Field() -> Data:
  Sigma<&2, &2, String, _ => String>

# whether a name, in small letters, is one that thalia or the server writes, or
# speaks of the connection
def owned(+name: String) -> Bool:
  Bool.or(String.eq(name, "content-type"),
    Bool.or(String.eq(name, "content-length"),
    Bool.or(String.eq(name, "transfer-encoding"),
    Bool.or(String.eq(name, "connection"),
    Bool.or(String.eq(name, "keep-alive"),
    Bool.or(String.eq(name, "upgrade"),
    Bool.or(String.eq(name, "te"), String.eq(name, "trailer"))))))))

# a control character that no value may hold: any but a tab (RFC 9110 §5.5)
def control(+cp: U32) -> Bool:
  Bool.or(Bool.and(U32.is_lt(cp, 32), U32.is_ne(cp, 9)),
    U32.is_eq(cp, 127))

# whether a value holds no such character. One beyond ASCII is none
def clean(value: String) -> Bool:
  match value:
    case SNil{}:
      True{}
    case SCon{Chr{+cp}, more}:
      Bool.and(Bool.not(control(cp)), clean(more))

# whether a header may be sent: its name is a token that is nobody else's, and
# its value is clean
def fine(+name: String, value: String) -> Bool:
  Bool.and(Safe.token(name),
    Bool.and(Bool.not(owned(String.to_lower(name))), clean(value)))

# whether every one of these may
def sound(fields: List<&2, Field()>) -> Bool:
  match fields:
    case Nil{}:
      True{}
    case Con{(name, value), more}:
      Bool.and(fine(name, value), sound(more))

# headers as the server takes them, in their order
def written(fields: List<&2, Field()>) -> List<&2, Http.Header>:
  match fields:
    case Nil{}:
      Nil{}
    case Con{(name, value), more}:
      Http.H{name, value} <> written(more)
