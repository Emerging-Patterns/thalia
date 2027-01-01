# thalia-mcp/src/tools: which operations of an app's document are tools, and
# which name of those given is no operation's.
import Base
import ezmcp@0.22.0.0/src/openapi.bend as Openapi

# which operations are tools, by their tools' names
type Which is Data:
  All{}
  Only{names: List<&2, String>}
  But{names: List<&2, String>}

# what a server says of itself to a model, and which operations are its tools
type Tools is Data:
  Tools{instructions: String, which: Which}

# whether the operation of this name is a tool
def is_chosen(which: Which, +name: String) -> Bool:
  match which:
    case All{}:
      True{}
    case Only{names}:
      Openapi.taken(names, name)
    case But{names}:
      Bool.not(Openapi.taken(names, name))

def chosen.at(
  yes: Bool,
  one: Openapi.Op,
  rest: List<&2, Openapi.Op>
) -> List<&2, Openapi.Op>:
  match yes:
    case True{}:
      one <> rest
    case False{}:
      rest

# the operations that are tools, in their order
def chosen(+which: Which, ops: List<&2, Openapi.Op>) -> List<&2, Openapi.Op>:
  match ops:
    case []:
      []
    case +one <> rest:
      chosen.at(is_chosen(which, Openapi.name(one)), one, chosen(which, rest))

def missing.at(
  has: Bool,
  name: String,
  later: Maybe<&2, String>
) -> Maybe<&2, String>:
  match has:
    case True{}:
      later
    case False{}:
      Some{name}

# the first of these names that isn't among those there are
def missing(
  names: List<&2, String>,
  +there: List<&2, String>
) -> Maybe<&2, String>:
  match names:
    case []:
      None{}
    case +name <> rest:
      missing.at(Openapi.taken(there, name), name, missing(rest, there))

# the first name given that is no operation's
def absent(which: Which, ops: List<&2, Openapi.Op>) -> Maybe<&2, String>:
  match which:
    case All{}:
      None{}
    case Only{names}:
      missing(names, Openapi.names(ops))
    case But{names}:
      missing(names, Openapi.names(ops))
