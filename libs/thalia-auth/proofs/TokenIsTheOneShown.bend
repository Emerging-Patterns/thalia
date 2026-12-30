# proofs of laws/TokenIsTheOneShown.bend
import Base
import ../laws/TokenIsTheOneShown.bend as Laws
import ../src/token.bend as Token

def Laws.sent_shown(ch, more, clear):
  %Equal.sym(Bool, Token.blank(SCon{ch, more}), False{}, clear) :
    {Bool.pick(Maybe<&2, String>, _, None{}, Some{SCon{ch, more}})
      == Some{SCon{ch, more}} : Maybe<&2, String>}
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
