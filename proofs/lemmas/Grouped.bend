# Finding among the routes of a group, then among those after it, is finding
# among both.
import Base
import ezhttp@0.61.0.0/src/qs.bend as Qs
import ../../src/document.bend as D
import ../../src/route.bend as R

# what is found is the same when what comes after a route finds the same
law found_same:
  for +slots: Maybe<&2, List<&2, Qs.Kv()>>
  for +same: Bool
  for +verb: String
  for run: R.Asked -> IO(R.Said)
  for -one: List<&2, String> -> R.Found
  for -two: List<&2, String> -> R.Found
  for +seen: List<&2, String>
  for ih: @+saw: List<&2, String> -> {one(saw) == two(saw) : R.Found}
  {R.found(slots, same, verb, run, one, seen)
    == R.found(slots, same, verb, run, two, seen) : R.Found}

def found_same(slots, same, verb, run, one, two, seen, ih):
  match slots same:
    case None{} _:
      ih(seen)
    case Some{_} False{}:
      ih(verb <> seen)
    case Some{+pairs} True{}:
      {==}

# and so among routes
law same_after:
  for routes: List<&1, R.Route<R.Sound{}>>
  for +verb: String
  for +parts: List<&2, String>
  for +seen: List<&2, String>
  for -one: List<&2, String> -> R.Found
  for -two: List<&2, String> -> R.Found
  for ih: @+saw: List<&2, String> -> {one(saw) == two(saw) : R.Found}
  {R.find.then(routes, verb, parts, seen, one)
    == R.find.then(routes, verb, parts, seen, two) : R.Found}

def same_after(routes, verb, parts, seen, one, two, ih):
  match routes:
    case Nil{}:
      ih(seen)
    case Con{R.Route{D.Doc{+of, +path, _, _, _, _, _, _, _, _}, run}, more}:
      found_same(R.matched(path, parts), String.eq(of, verb), of, run,
        saw => R.find.then(more, verb, parts, saw, one),
        saw => R.find.then(more, verb, parts, saw, two), seen,
        saw => same_after(more, verb, parts, saw, one, two, ih))
    case Con{R.Group{_, inner}, more}:
      same_after(inner, verb, parts, seen,
        saw => R.find.then(more, verb, parts, saw, one),
        saw => R.find.then(more, verb, parts, saw, two),
        saw => same_after(more, verb, parts, saw, one, two, ih))
    case Con{R.Never{gone, _}, _}:
      match gone:

# finding among one list and then another is finding among the two joined
law joined:
  for one: List<&1, R.Route<R.Sound{}>>
  for two: List<&1, R.Route<R.Sound{}>>
  for +verb: String
  for +parts: List<&2, String>
  for +seen: List<&2, String>
  for -next: List<&2, String> -> R.Found
  {R.find.then(one, verb, parts, seen,
      saw => R.find.then(two, verb, parts, saw, next))
    == R.find.then(List.append(&1, R.Route<R.Sound{}>, one, two), verb, parts,
      seen, next) : R.Found}

def joined(one, two, verb, parts, seen, next):
  match one:
    case Nil{}:
      {==}
    case Con{R.Route{D.Doc{+of, +path, _, _, _, _, _, _, _, _}, run}, more}:
      found_same(R.matched(path, parts), String.eq(of, verb), of, run,
        saw => R.find.then(more, verb, parts, saw,
          later => R.find.then(two, verb, parts, later, next)),
        saw => R.find.then(List.append(&1, R.Route<R.Sound{}>, more, two),
          verb, parts, saw, next),
        seen, saw => joined(more, two, verb, parts, saw, next))
    case Con{R.Group{_, inner}, more}:
      same_after(inner, verb, parts, seen,
        saw => R.find.then(more, verb, parts, saw,
          later => R.find.then(two, verb, parts, later, next)),
        saw => R.find.then(List.append(&1, R.Route<R.Sound{}>, more, two),
          verb, parts, saw, next),
        saw => joined(more, two, verb, parts, saw, next))
    case Con{R.Never{gone, _}, _}:
      match gone:
