# The page asks for openapi.json by a way that is relative to where it was
# served, and its script sends requests beside that document, so that it works
# behind a proxy that serves the API under a prefix. That way climbs once for
# every part of the page's path after the first: at "/docs" it is "./", at
# "/help/docs" it is "./../". It is all of the path that gets into a page, and
# it is made of dots and slashes, so no path can write anything into one.
#
# The files of Scalar and Swagger UI are not beside the page: they are in the
# folder the plugin was given (src/pins.bend's, unless the app gives its own).
#
# Trusted, not proved: that the browser resolves a relative URL as RFC 3986
# says, and that the script of each page takes this way (tests/smoke.sh holds
# its text; only a browser runs it).
import Base
import ../main.bend as Docs

# whether a text is dots and slashes, and nothing else
def dotted(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{+ch, more}:
      Bool.and(Bool.or(Char.is_eq('.', ch), Char.is_eq('/', ch)), dotted(more))

# LAW: the parts of a path each climb, so two paths together climb as often as
# the two and the `/` between them
law each_part_climbs:
  for +above: String
  for +below: String
  {Docs.ups(String.append(above, SCon{'/', below}))
    == String.append(Docs.ups(above), String.append("../", Docs.ups(below))) : String}

# LAW: the way is from the page's own folder, then as far up as the path goes
# after its first `/`
law the_way_climbs_from_here:
  for +path: String
  {Docs.root(SCon{'/', path}) == String.append("./", Docs.ups(path)) : String}

# LAW: whatever the path, the way is dots and slashes
law the_way_is_dots_and_slashes:
  for +path: String
  {dotted(Docs.root(path)) == True{} : Bool}
