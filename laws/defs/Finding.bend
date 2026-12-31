# The routes that a path is known to, and those that answer a request.
import Base
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ../../src/document.bend as D
import ../../src/route.bend as R

# whether a path is a route's: part by part the same text, or for a `{name}`
# any text but an empty one
def known(path: String, parts: List<&2, String>) -> Bool:
  Maybe.is_some(&2, List<&2, Qs.Kv()>, R.slots(String.split(path, '/'), parts))

# the methods of the routes that a path is known to, the last one first, before
# these
def known_as(
  routes: List<&1, R.Route<R.Sound{}>>,
  +parts: List<&2, String>,
  +seen: List<&2, String>
) -> List<&2, String>:
  match routes:
    case Nil{}:
      seen
    case Con{R.Route{D.Doc{of, path, _, _, _, _, _, _, _, _}, _}, more}:
      known_as(more, parts,
        Bool.pick(List<&2, String>, known(path, parts), of <> seen, seen))
    case Con{R.Group{_, inner}, more}:
      known_as(more, parts, known_as(inner, parts, seen))
    case Con{R.Never{gone, _}, _}:
      match gone:

# whether a path and method are some route's
def any_answers(
  routes: List<&1, R.Route<R.Sound{}>>,
  +verb: String,
  +parts: List<&2, String>
) -> Bool:
  match routes:
    case Nil{}:
      False{}
    case Con{R.Route{D.Doc{of, path, _, _, _, _, _, _, _, _}, _}, more}:
      Bool.or(Bool.and(known(path, parts), String.eq(of, verb)),
        any_answers(more, verb, parts))
    case Con{R.Group{_, inner}, more}:
      Bool.or(any_answers(inner, verb, parts), any_answers(more, verb, parts))
    case Con{R.Never{gone, _}, _}:
      match gone:
