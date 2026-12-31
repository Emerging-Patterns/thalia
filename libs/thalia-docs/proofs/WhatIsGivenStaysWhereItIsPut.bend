# proofs of laws/WhatIsGivenStaysWhereItIsPut.bend
import Base
import ../laws/WhatIsGivenStaysWhereItIsPut.bend as Laws
import ../main.bend as Docs

# a character as `escaped` writes it, before a text that holds no mark
law quoted_one:
  for +ch: Char
  for +rest: String
  for +amp: Bool
  for +two: Bool
  for +one: Bool
  for +less: Bool
  for +more: Bool
  for +no_two: {Char.is_eq('"', ch) == two : Bool}
  for +no_one: {Char.is_eq('\'', ch) == one : Bool}
  for +no_less: {Char.is_eq('<', ch) == less : Bool}
  for +no_more: {Char.is_eq('>', ch) == more : Bool}
  for +so: {Laws.unquoted(rest) == True{} : Bool}
  {Laws.unquoted(String.append(Bool.pick(String, amp, "&amp;",
      Bool.pick(String, two, "&quot;",
      Bool.pick(String, one, "&#39;",
      Bool.pick(String, less, "&lt;",
      Bool.pick(String, more, "&gt;",
      SCon{ch, SNil{}}))))), rest))
    == True{} : Bool}

def quoted_one(ch, rest, amp, two, one, less, more, no_two, no_one, no_less, no_more, so):
  match amp:
    case True{}:
      so
    case False{}:
      match two:
        case True{}:
          so
        case False{}:
          match one:
            case True{}:
              so
            case False{}:
              match less:
                case True{}:
                  so
                case False{}:
                  match more:
                    case True{}:
                      so
                    case False{}:
                      %Equal.sym(Bool, Char.is_eq('"', ch), False{}, no_two) :
                        {Bool.and(Bool.not(Bool.or(_, Bool.or(Char.is_eq('\'', ch),
                          Bool.or(Char.is_eq('<', ch), Char.is_eq('>', ch))))),
                         Laws.unquoted(rest)) == True{} : Bool}
                      %Equal.sym(Bool, Char.is_eq('\'', ch), False{}, no_one) :
                        {Bool.and(Bool.not(Bool.or(False{}, Bool.or(_,
                          Bool.or(Char.is_eq('<', ch), Char.is_eq('>', ch))))),
                         Laws.unquoted(rest)) == True{} : Bool}
                      %Equal.sym(Bool, Char.is_eq('<', ch), False{}, no_less) :
                        {Bool.and(Bool.not(Bool.or(False{}, Bool.or(False{}, Bool.or(_, Char.is_eq('>', ch))))),
                         Laws.unquoted(rest)) == True{} : Bool}
                      %Equal.sym(Bool, Char.is_eq('>', ch), False{}, no_more) :
                        {Bool.and(Bool.not(Bool.or(False{}, Bool.or(False{}, Bool.or(False{}, _)))),
                         Laws.unquoted(rest)) == True{} : Bool}
                      so

def Laws.an_attribute_is_not_left(text):
  match text:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      quoted_one(ch, Docs.escaped(more), Char.is_eq('&', ch), Char.is_eq('"', ch),
        Char.is_eq('\'', ch), Char.is_eq('<', ch), Char.is_eq('>', ch), {==}, {==}, {==}, {==},
        Laws.an_attribute_is_not_left(more))

# a character as `sourced` writes it, before a text that holds no mark
law broken_one:
  for +ch: Char
  for +rest: String
  for +semi: Bool
  for +comma: Bool
  for +space: Bool
  for +no_semi: {Char.is_eq(';', ch) == semi : Bool}
  for +no_comma: {Char.is_eq(',', ch) == comma : Bool}
  for +no_space: {Char.is_eq(' ', ch) == space : Bool}
  for +so: {Laws.unbroken(rest) == True{} : Bool}
  {Laws.unbroken(String.append(Bool.pick(String, semi, "%3B",
      Bool.pick(String, comma, "%2C",
      Bool.pick(String, space, "%20",
      SCon{ch, SNil{}}))), rest))
    == True{} : Bool}

def broken_one(ch, rest, semi, comma, space, no_semi, no_comma, no_space, so):
  match semi:
    case True{}:
      so
    case False{}:
      match comma:
        case True{}:
          so
        case False{}:
          match space:
            case True{}:
              so
            case False{}:
              %Equal.sym(Bool, Char.is_eq(';', ch), False{}, no_semi) :
                {Bool.and(Bool.not(Bool.or(_, Bool.or(Char.is_eq(',', ch), Char.is_eq(' ', ch)))),
                 Laws.unbroken(rest)) == True{} : Bool}
              %Equal.sym(Bool, Char.is_eq(',', ch), False{}, no_comma) :
                {Bool.and(Bool.not(Bool.or(False{}, Bool.or(_, Char.is_eq(' ', ch)))),
                 Laws.unbroken(rest)) == True{} : Bool}
              %Equal.sym(Bool, Char.is_eq(' ', ch), False{}, no_space) :
                {Bool.and(Bool.not(Bool.or(False{}, Bool.or(False{}, _))),
                 Laws.unbroken(rest)) == True{} : Bool}
              so

def Laws.a_source_is_not_left(text):
  match text:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      broken_one(ch, Docs.sourced(more), Char.is_eq(';', ch), Char.is_eq(',', ch),
        Char.is_eq(' ', ch), {==}, {==}, {==}, Laws.a_source_is_not_left(more))
