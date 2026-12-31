# Which requests a list of entries opens. A request is open exactly when an
# entry is its path, letter for letter, or names its method and its path. An
# entry that is the path opens every method of it. An entry that names a method
# is what stands before the first blank, the method, and what stands after it,
# the path: it opens that method of that path only. Methods are compared letter
# for letter, case and all (RFC 9110 §9.1); the one exception is that GET opens
# HEAD too, which thalia answers as GET (thalia's
# laws/HeadIsAnsweredAsGet.bend). HEAD opens HEAD alone.
#
# An entry that is written wrong opens no more than it says: without a blank it
# names no method; with a blank before the method or two after it, it names none
# or no path; its method may not start with "/", nor its path with anything but
# "/" (or be "*"); and a method nobody sends is opened only to who sends it.
# Such an entry can still be, letter for letter, the path of a request that has
# a blank in its path, which no request line can have.
#
# The plugin and the OpenAPI document ask the same function
# (laws/DocumentAsksForTheToken.bend).
import Base
import ezhttp@0.60.0.0/src/http.bend as Http
import ezhttp@0.60.0.0/src/qs.bend as Qs
import ../main.bend as Auth
import ../src/openapi.bend as Openapi

# LAW: the plugin asks that of a request's method and path
law plugin_asks:
  for +open: List<&2, String>
  for +method: String
  for +target: String
  for headers: List<&2, Http.Header>
  for body: String
  {Auth.opened(open, Http.Request{method, target, headers, body})
    == Openapi.opens(open, method, Qs.target.path(target)) : Bool}

# LAW: an entry that is the path opens it for every method
law path_opens_all:
  for +open: List<&2, String>
  for +method: String
  for +path: String
  for +listed: {Openapi.among(path, open) == True{} : Bool}
  {Openapi.opens(open, method, path) == True{} : Bool}

# LAW: what no entry is the path of, or names, is closed
law unnamed_closed:
  for +open: List<&2, String>
  for +method: String
  for +path: String
  for +unlisted: {Openapi.among(path, open) == False{} : Bool}
  for +unnamed: {Openapi.allowed(open, method, path) == False{} : Bool}
  {Openapi.opens(open, method, path) == False{} : Bool}

# LAW: what a list names is what one of its entries names
law each_entry:
  for +entry: String
  for +more: List<&2, String>
  for +method: String
  for +path: String
  {Openapi.allowed(entry <> more, method, path) == Bool.or(
      Openapi.allows(entry, method, path),
      Openapi.allowed(more, method, path)) : Bool}

# LAW: a method, a blank and a path name that method of that path, and no other
# path
law written:
  for +verb: String
  for +path: String
  for +method: String
  for +asked: String
  for +word: {Openapi.held(' ', verb) == False{} : Bool}
  for +like: {Openapi.method_like(verb) == True{} : Bool}
  {Openapi.allows(verb ++ SCon{' ', path}, method, asked) == Bool.and(
      Openapi.names(verb, method),
      Bool.and(String.eq(asked, path), Openapi.rooted(path))) : Bool}

# LAW: so such an entry leaves every other method closed
law only_its_method:
  for +verb: String
  for +path: String
  for +method: String
  for +asked: String
  for +word: {Openapi.held(' ', verb) == False{} : Bool}
  for +like: {Openapi.method_like(verb) == True{} : Bool}
  for +other: {Openapi.names(verb, method) == False{} : Bool}
  for +unlisted: {Openapi.among(asked, [verb ++ SCon{' ', path}]) == False{}
    : Bool}
  {Openapi.opens([verb ++ SCon{' ', path}], method, asked) == False{} : Bool}

# LAW: GET names GET and HEAD
law get_names_head:
  for +method: String
  {Openapi.names("GET", method) == Bool.or(String.eq(method, "GET"),
    String.eq(method, "HEAD")) : Bool}

# LAW: any other method names itself, letter for letter
law others_name_themselves:
  for +verb: String
  for +method: String
  for +other: {String.eq(verb, "GET") == False{} : Bool}
  {Openapi.names(verb, method) == String.eq(method, verb) : Bool}

# LAW: an entry without a blank names nothing
law blankless_names_none:
  for +entry: String
  for +method: String
  for +path: String
  for +word: {Openapi.held(' ', entry) == False{} : Bool}
  {Openapi.allows(entry, method, path) == False{} : Bool}

# LAW: nor does one that starts with a blank
law leading_blank_names_none:
  for +rest: String
  for +method: String
  for +path: String
  {Openapi.allows(SCon{' ', rest}, method, path) == False{} : Bool}

# LAW: nor one whose path is not written from the root
law unrooted_names_none:
  for +verb: String
  for +path: String
  for +method: String
  for +asked: String
  for +word: {Openapi.held(' ', verb) == False{} : Bool}
  for +off: {Openapi.rooted(path) == False{} : Bool}
  {Openapi.allows(verb ++ SCon{' ', path}, method, asked) == False{} : Bool}

# LAW: which is what two blanks after the method make of a path
law two_blanks_names_none:
  for +verb: String
  for +path: String
  for +method: String
  for +asked: String
  for +word: {Openapi.held(' ', verb) == False{} : Bool}
  {Openapi.allows(verb ++ SCon{' ', SCon{' ', path}}, method, asked)
    == False{} : Bool}
