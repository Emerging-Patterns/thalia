# the headers of CORS that answer a request, and a reply's headers without them
import Base
import ezhttp@0.61.0.0/src/cors.bend as Rules
import ezhttp@0.61.0.0/src/http.bend as Http

# whether a header of this name is the plugin's to say, in any letters
def mine(name: String) -> Bool:
  Rules.cors.hit(String.to_lower(name), [
    "access-control-allow-origin", "access-control-allow-credentials",
    "access-control-expose-headers", "access-control-allow-methods",
    "access-control-allow-headers", "access-control-max-age"])

# a header in front of the rest, unless it is the plugin's
def unless(
  taken: Bool,
  header: Http.Header,
  rest: List<&2, Http.Header>
) -> List<&2, Http.Header>:
  match taken:
    case True{}:
      rest
    case False{}:
      header <> rest

# the headers that are not the plugin's, in their order
def others(headers: List<&2, Http.Header>) -> List<&2, Http.Header>:
  match headers:
    case Nil{}:
      Nil{}
    case Con{Http.H{+name, value}, more}:
      unless(mine(name), Http.H{name, value}, others(more))
