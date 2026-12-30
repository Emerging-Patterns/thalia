# The page asks for openapi.json, and sends its requests, by a way that is
# relative to where it was served, so that it works behind a proxy that serves
# the API under a prefix. That way climbs once for every part of the page's path
# after the first: at "/docs" it is "./", at "/help/docs" it is "./../".
#
# Trusted, not proved: that the browser resolves a relative URL as RFC 3986
# says, and that the page's script takes this way (tests/page.sh).
import Base
import ../main.bend as Docs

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
