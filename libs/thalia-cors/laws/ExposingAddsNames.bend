# A page on another origin reads only a few headers of a reply unless the reply
# names more (Fetch, "CORS-safelisted response-header name"), a `Location` among
# those it can't. `exposing(names, cfg)` adds these names to those of `cfg`, in
# their order, and changes nothing else of who may ask or with what.
import Base
import ezhttp@0.61.0.0/src/cors.bend as Rules
import ../main.bend as Cors

# LAW: the names are added after those there were, and the rest is the same
law names_added:
  for +origins: List<&2, String>
  for +methods: List<&2, String>
  for +allowed: List<&2, String>
  for +credentials: Bool
  for +max_age: String
  for +expose: List<&2, String>
  for +names: List<&2, String>
  {Cors.exposing(names, Rules.Cfg{origins, methods, allowed, credentials,
      max_age, expose})
    == Rules.Cfg{origins, methods, allowed, credentials, max_age,
      List.append(&2, String, expose, names)} : Rules.Cfg}
