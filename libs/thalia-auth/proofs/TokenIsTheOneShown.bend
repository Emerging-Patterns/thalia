# proofs of laws/TokenIsTheOneShown.bend
import Base
import ../laws/TokenIsTheOneShown.bend as Laws
import ../src/token.bend as Token

# a text that doesn't start with a space is left as it is
law kept:
  for +ch: Char
  for +more: String
  for +space: Bool
  for +same: {Char.is_eq(ch, ' ') == space : Bool}
  for +off: {space == False{} : Bool}
  {Token.unspaced(SCon{ch, more}) == SCon{ch, more} : String}

def kept(ch, more, space, same, off):
  %Equal.sym(Bool, Char.is_eq(ch, ' '), False{},
    Equal.trans(Bool, Char.is_eq(ch, ' '), space, False{}, same, off)) :
    {Token.unspaced.at(_, ch, more, _u => Token.unspaced(more))
      == SCon{ch, more} : String}
  {==}

# whether the first character is a space, when the text doesn't start with one
law not_spaced:
  for +ch: Char
  for +more: String
  for +space: Bool
  for +same: {Char.is_eq(ch, ' ') == space : Bool}
  for +first: {String.starts_with(SCon{ch, more}, " ") == False{} : Bool}
  {space == False{} : Bool}

def not_spaced(ch, more, space, same, first):
  match space:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, String.starts_with(SCon{ch, more}, " "),
        False{}, Equal.cong(Bool, Bool,
          xx => String.starts_with.go.if("", more, xx), True{},
          Char.is_eq(ch, ' '),
          Equal.sym(Bool, Char.is_eq(ch, ' '), True{}, same)), first)

# the first of what is no blank is no space
law no_space:
  for +space: Bool
  for +tab: Bool
  for +rest: Bool
  for +clear: {Bool.or(Bool.or(space, tab), rest) == False{} : Bool}
  {space == False{} : Bool}

def no_space(space, tab, rest, clear):
  match space:
    case False{}:
      {==}
    case True{}:
      clear

def Laws.sent_shown(ch, more, clear):
  %Equal.sym(String, Token.unspaced(SCon{ch, more}), SCon{ch, more},
    kept(ch, more, Char.is_eq(ch, ' '), {==},
      no_space(Char.is_eq(ch, ' '), Char.is_eq(ch, '\t'), Token.blank(more),
        clear))) : {Token.whole(_) == Some{SCon{ch, more}} : Maybe<&2, String>}
  %Equal.sym(Bool, Token.blank(SCon{ch, more}), False{}, clear) :
    {Bool.pick(Maybe<&2, String>, _, None{}, Some{SCon{ch, more}})
      == Some{SCon{ch, more}} : Maybe<&2, String>}
  {==}

def Laws.space_passed(rest):
  match rest:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

def Laws.after_spaces(rest, first):
  match rest:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      %Equal.sym(String, Token.unspaced(SCon{ch, more}), SCon{ch, more},
        kept(ch, more, Char.is_eq(ch, ' '), {==},
          not_spaced(ch, more, Char.is_eq(ch, ' '), {==}, first))) :
        {Token.whole(_) == Token.whole(SCon{ch, more}) : Maybe<&2, String>}
      {==}

def Laws.others_passed(name, value, more, other):
  %Equal.sym(Bool, String.eq(String.to_lower(name), "authorization"), False{},
    other) : {Token.only(Token.values.with(_, value, Token.values(more)))
      == Token.shown(more) : Maybe<&2, String>}
  {==}

def Laws.none_shown(name, value, other):
  Laws.others_passed(name, value, [], other)

def Laws.two_shown(one, two, more):
  {==}

def Laws.other_scheme(value, other):
  %Equal.sym(Bool, String.starts_with(String.to_lower(value), "bearer "),
    False{}, other) : {Token.after(_, value) == None{} : Maybe<&2, String>}
  {==}

def Laws.blank_none(txt, blank):
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      %Equal.sym(Bool, Token.blank(SCon{ch, more}), True{}, blank) :
        {Bool.pick(Maybe<&2, String>, _, None{}, Some{SCon{ch, more}}) == None{}
          : Maybe<&2, String>}
      {==}
