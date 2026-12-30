# The routes that a path is known to, and those that answer a request.
import Base
import ezhttp@0.39.0.0/src/qs.bend as Qs
import ../../src/document.bend as D
import ../../src/route.bend as R

# whether a path is a route's: part by part the same text, or for a `{name}`
# any text but an empty one
def known(path: String, parts: List<&2, String>) -> Bool:
  Maybe.is_some(&2, List<&2, Qs.Kv()>, R.slots(String.split(path, '/'), parts))

# whether a path is some route's
def any_known(routes: List<&1, R.Route>, +parts: List<&2, String>) -> Bool:
  match routes:
    case Nil{}:
      False{}
    case Con{R.Route{D.Doc{_, path, _, _, _, _, _}, _}, more}:
      Bool.or(known(path, parts), any_known(more, parts))

# whether a path and method are some route's
def any_answers(
  routes: List<&1, R.Route>,
  +verb: String,
  +parts: List<&2, String>
) -> Bool:
  match routes:
    case Nil{}:
      False{}
    case Con{R.Route{D.Doc{of, path, _, _, _, _, _}, _}, more}:
      Bool.or(Bool.and(known(path, parts), String.eq(of, verb)),
        any_answers(more, verb, parts))
