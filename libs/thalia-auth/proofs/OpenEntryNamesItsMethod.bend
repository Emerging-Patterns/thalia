# proofs of laws/OpenEntryNamesItsMethod.bend
import Base
import ../laws/OpenEntryNamesItsMethod.bend as Laws
import ../src/openapi.bend as Openapi

# nothing holds against what is false
law and_false:
  for +one: Bool
  {Bool.and(one, False{}) == False{} : Bool}

def and_false(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# what is or'd with false is itself
law or_false:
  for +one: Bool
  {Bool.or(one, False{}) == one : Bool}

def or_false(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

# the first of two that are false together is false
law first_false:
  for +one: Bool
  for +two: Bool
  for +none: {Bool.or(one, two) == False{} : Bool}
  {one == False{} : Bool}

def first_false(one, two, none):
  match one:
    case False{}:
      {==}
    case True{}:
      none

# and so is the second
law second_false:
  for +one: Bool
  for +two: Bool
  for +none: {Bool.or(one, two) == False{} : Bool}
  {two == False{} : Bool}

def second_false(one, two, none):
  match one two:
    case False{} _:
      none
    case True{} False{}:
      {==}
    case True{} True{}:
      none

# the method of a written entry is what stands before the blank
law verb_read:
  for +verb: String
  for +path: String
  for +word: {Openapi.held(' ', verb) == False{} : Bool}
  {Openapi.verb_of(verb ++ SCon{' ', path}) == verb : String}

def verb_read(verb, path, word):
  match verb:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      +first = first_false(Char.is_eq(' ', ch), Openapi.held(' ', more), word)
      +rest = second_false(Char.is_eq(' ', ch), Openapi.held(' ', more), word)
      %Equal.sym(Bool, Char.is_eq(' ', ch), False{}, first) :
        {Openapi.verb_of.at(_, ch, Openapi.verb_of(more ++ SCon{' ', path}))
          == SCon{ch, more} : String}
      Equal.cong(String, String, xs => SCon{ch, xs},
        Openapi.verb_of(more ++ SCon{' ', path}), more,
        verb_read(more, path, rest))

# and its path what stands after it
law path_read:
  for +verb: String
  for +path: String
  for +word: {Openapi.held(' ', verb) == False{} : Bool}
  {Openapi.path_of(verb ++ SCon{' ', path}) == path : String}

def path_read(verb, path, word):
  match verb:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      +first = first_false(Char.is_eq(' ', ch), Openapi.held(' ', more), word)
      +rest = second_false(Char.is_eq(' ', ch), Openapi.held(' ', more), word)
      %Equal.sym(Bool, Char.is_eq(' ', ch), False{}, first) :
        {Openapi.path_of.at(_, more ++ SCon{' ', path},
          Openapi.path_of(more ++ SCon{' ', path})) == path : String}
      path_read(more, path, rest)

# an entry without a blank has no path
law no_path:
  for +entry: String
  for +word: {Openapi.held(' ', entry) == False{} : Bool}
  {Openapi.path_of(entry) == "" : String}

def no_path(entry, word):
  match entry:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      +first = first_false(Char.is_eq(' ', ch), Openapi.held(' ', more), word)
      +rest = second_false(Char.is_eq(' ', ch), Openapi.held(' ', more), word)
      %Equal.sym(Bool, Char.is_eq(' ', ch), False{}, first) :
        {Openapi.path_of.at(_, more, Openapi.path_of(more)) == "" : String}
      no_path(more, rest)

# an entry whose path is not from the root names nothing
law off_root:
  for +entry: String
  for +method: String
  for +asked: String
  for +off: {Openapi.rooted(Openapi.path_of(entry)) == False{} : Bool}
  {Openapi.allows(entry, method, asked) == False{} : Bool}

def off_root(entry, method, asked, off):
  +verb = Openapi.verb_of(entry)
  +at = Openapi.path_of(entry)
  %Equal.sym(Bool, Openapi.rooted(at), False{}, off) :
    {Bool.and(Openapi.method_like(verb), Bool.and(
      Openapi.names(verb, method), Bool.and(String.eq(asked, at), _)))
      == False{} : Bool}
  %Equal.sym(Bool, Bool.and(String.eq(asked, at), False{}), False{},
    and_false(String.eq(asked, at))) :
    {Bool.and(Openapi.method_like(verb), Bool.and(
      Openapi.names(verb, method), _)) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(Openapi.names(verb, method), False{}), False{},
    and_false(Openapi.names(verb, method))) :
    {Bool.and(Openapi.method_like(verb), _) == False{} : Bool}
  and_false(Openapi.method_like(verb))

def Laws.plugin_asks(open, method, target, headers, body):
  {==}

def Laws.path_opens_all(open, method, path, listed):
  %Equal.sym(Bool, Openapi.among(path, open), True{}, listed) :
    {Bool.or(_, Openapi.allowed(open, method, path)) == True{} : Bool}
  {==}

def Laws.unnamed_closed(open, method, path, unlisted, unnamed):
  %Equal.sym(Bool, Openapi.among(path, open), False{}, unlisted) :
    {Bool.or(_, Openapi.allowed(open, method, path)) == False{} : Bool}
  %Equal.sym(Bool, Openapi.allowed(open, method, path), False{}, unnamed) :
    {Bool.or(False{}, _) == False{} : Bool}
  {==}

def Laws.each_entry(entry, more, method, path):
  {==}

def Laws.written(verb, path, method, asked, word, like):
  %Equal.sym(String, Openapi.verb_of(verb ++ SCon{' ', path}), verb,
    verb_read(verb, path, word)) :
    {Bool.and(Openapi.method_like(_), Bool.and(Openapi.names(_, method),
      Bool.and(
        String.eq(asked, Openapi.path_of(verb ++ SCon{' ', path})),
        Openapi.rooted(Openapi.path_of(verb ++ SCon{' ', path})))))
      == Bool.and(Openapi.names(verb, method),
        Bool.and(String.eq(asked, path), Openapi.rooted(path))) : Bool}
  %Equal.sym(String, Openapi.path_of(verb ++ SCon{' ', path}), path,
    path_read(verb, path, word)) :
    {Bool.and(Openapi.method_like(verb), Bool.and(
      Openapi.names(verb, method),
      Bool.and(String.eq(asked, _), Openapi.rooted(_))))
      == Bool.and(Openapi.names(verb, method),
        Bool.and(String.eq(asked, path), Openapi.rooted(path))) : Bool}
  %Equal.sym(Bool, Openapi.method_like(verb), True{}, like) :
    {Bool.and(_, Bool.and(Openapi.names(verb, method),
      Bool.and(String.eq(asked, path), Openapi.rooted(path))))
      == Bool.and(Openapi.names(verb, method),
        Bool.and(String.eq(asked, path), Openapi.rooted(path))) : Bool}
  {==}

def Laws.only_its_method(
  verb,
  path,
  method,
  asked,
  word,
  like,
  other,
  unlisted
):
  +entry = verb ++ SCon{' ', path}
  +rest = Bool.and(String.eq(asked, path), Openapi.rooted(path))
  %Equal.sym(Bool, Openapi.among(asked, [entry]), False{}, unlisted) :
    {Bool.or(_, Bool.or(Openapi.allows(entry, method, asked), False{}))
      == False{} : Bool}
  %Equal.sym(Bool, Openapi.allows(entry, method, asked),
    Bool.and(Openapi.names(verb, method), rest),
    Laws.written(verb, path, method, asked, word, like)) :
    {Bool.or(False{}, Bool.or(_, False{})) == False{} : Bool}
  %Equal.sym(Bool, Openapi.names(verb, method), False{}, other) :
    {Bool.or(False{}, Bool.or(Bool.and(_, rest), False{})) == False{} : Bool}
  {==}

def Laws.get_names_head(method):
  {==}

def Laws.others_name_themselves(verb, method, other):
  %Equal.sym(Bool, String.eq(verb, "GET"), False{}, other) :
    {Bool.or(String.eq(method, verb),
      Bool.and(_, String.eq(method, "HEAD"))) == String.eq(method, verb) : Bool}
  or_false(String.eq(method, verb))

def Laws.blankless_names_none(entry, method, path, word):
  off_root(entry, method, path,
    Equal.cong(String, Bool, xs => Openapi.rooted(xs),
      Openapi.path_of(entry), "", no_path(entry, word)))

def Laws.leading_blank_names_none(rest, method, path):
  {==}

def Laws.unrooted_names_none(verb, path, method, asked, word, off):
  off_root(verb ++ SCon{' ', path}, method, asked,
    Equal.trans(Bool,
      Openapi.rooted(Openapi.path_of(verb ++ SCon{' ', path})),
      Openapi.rooted(path), False{},
      Equal.cong(String, Bool, xs => Openapi.rooted(xs),
        Openapi.path_of(verb ++ SCon{' ', path}), path,
        path_read(verb, path, word)),
      off))

def Laws.two_blanks_names_none(verb, path, method, asked, word):
  Laws.unrooted_names_none(verb, SCon{' ', path}, method, asked, word, {==})
