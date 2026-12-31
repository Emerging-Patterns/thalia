# proofs of laws/CookiesAreReadAsSent.bend
import Base
import ezhttp@0.54.0.0/src/http.bend as Http
import ezhttp@0.54.0.0/src/qs.bend as Qs
import 0xc5e55043351cdf0f8efa120da1a9b207/src/facts/bools.bend as Bools
import ../laws/CookiesAreReadAsSent.bend as Laws
import ../laws/defs/Cookies.bend as Defs
import ../src/cookies.bend as C

# --- cutting at `;` ---

# two characters put on pieces, with pieces after
law push_push:
  for +char: Char
  for +head: Char
  for +list: List<&2, String>
  for +more: List<&2, String>
  {String.split.push(char,
      List.append(&2, String, String.split.push(head, list), more))
    == List.append(&2, String,
      String.split.push(char, String.split.push(head, list)), more)
    : List<&2, String>}

def push_push(_char, _head, list, _more):
  match list:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a character more on what a text is cut into, with pieces after
law push_cut:
  for +char: Char
  for +head: Char
  for +list: List<&2, String>
  for +cut: Bool
  for +more: List<&2, String>
  {String.split.push(char,
      List.append(&2, String, String.split.fin(head, list, cut), more))
    == List.append(&2, String,
      String.split.push(char, String.split.fin(head, list, cut)), more)
    : List<&2, String>}

def push_cut(char, head, list, cut, more):
  match cut:
    case True{}:
      {==}
    case False{}:
      push_push(char, head, list, more)

# the same of the pieces of a text, which are one at least
law push_first:
  for +char: Char
  for +text: String
  for +more: List<&2, String>
  {String.split.push(char,
      List.append(&2, String, String.split(text, ';'), more))
    == List.append(&2, String,
      String.split.push(char, String.split(text, ';')), more)
    : List<&2, String>}

def push_first(char, text, more):
  match text:
    case SNil{}:
      {==}
    case SCon{+head, +rest}:
      push_cut(char, head, String.split(rest, ';'), Char.is_eq(head, ';'), more)

# a character before two texts' pieces
law fin_two:
  for +head: Char
  for +one: String
  for +two: List<&2, String>
  for +cut: Bool
  {String.split.fin(head,
      List.append(&2, String, String.split(one, ';'), two), cut)
    == List.append(&2, String,
      String.split.fin(head, String.split(one, ';'), cut), two)
    : List<&2, String>}

def fin_two(head, one, two, cut):
  match cut:
    case True{}:
      {==}
    case False{}:
      push_first(head, one, two)

# the pieces of two texts with a `;` between them
law split_two:
  for +one: String
  for +two: String
  {String.split(one ++ ";" ++ two, ';')
    == List.append(&2, String, String.split(one, ';'), String.split(two, ';'))
    : List<&2, String>}

def split_two(one, two):
  match one:
    case SNil{}:
      {==}
    case SCon{+head, +rest}:
      %Equal.sym(List<&2, String>, String.split(rest ++ ";" ++ two, ';'),
        List.append(&2, String, String.split(rest, ';'), String.split(two, ';')),
        split_two(rest, two)) :
        {String.split.fin(head, _, Char.is_eq(head, ';'))
          == List.append(&2, String, String.split.fin(head,
            String.split(rest, ';'), Char.is_eq(head, ';')),
            String.split(two, ';')) : List<&2, String>}
      fin_two(head, rest, String.split(two, ';'), Char.is_eq(head, ';'))

# a cookie before two lists
law added_two:
  for +got: Maybe<&2, Qs.Kv()>
  for +one: List<&2, Qs.Kv()>
  for +two: List<&2, Qs.Kv()>
  {C.added(got, List.append(&2, Qs.Kv(), one, two))
    == List.append(&2, Qs.Kv(), C.added(got, one), two) : List<&2, Qs.Kv()>}

def added_two(got, _one, _two):
  match got:
    case None{}:
      {==}
    case Some{Tuple{_, _}}:
      {==}

# the cookies of two lists of pieces
law pieces_two:
  for +one: List<&2, String>
  for +two: List<&2, String>
  {C.pieces(List.append(&2, String, one, two))
    == List.append(&2, Qs.Kv(), C.pieces(one), C.pieces(two))
    : List<&2, Qs.Kv()>}

def pieces_two(one, two):
  match one:
    case Nil{}:
      {==}
    case Con{+piece, +more}:
      %Equal.sym(List<&2, Qs.Kv()>,
        C.pieces(List.append(&2, String, more, two)),
        List.append(&2, Qs.Kv(), C.pieces(more), C.pieces(two)),
        pieces_two(more, two)) :
        {C.added(C.cut(piece), _)
          == List.append(&2, Qs.Kv(), C.added(C.cut(piece), C.pieces(more)),
            C.pieces(two)) : List<&2, Qs.Kv()>}
      added_two(C.cut(piece), C.pieces(more), C.pieces(two))

def Laws.cut_at_semicolons(one, two):
  %Equal.sym(List<&2, String>, String.split(one ++ ";" ++ two, ';'),
    List.append(&2, String, String.split(one, ';'), String.split(two, ';')),
    split_two(one, two)) :
    {C.pieces(_) == List.append(&2, Qs.Kv(), C.pairs(one), C.pairs(two))
      : List<&2, Qs.Kv()>}
  pieces_two(String.split(one, ';'), String.split(two, ';'))

# --- one piece ---

# a text with no `;` is one piece
law one_piece:
  for +text: String
  for +plain: {Defs.free(text, ';') == True{} : Bool}
  {String.split(text, ';') == [text] : List<&2, String>}

def one_piece(text, plain):
  match text:
    case SNil{}:
      {==}
    case SCon{+head, +rest}:
      +first = {Bool.not(Char.is_eq(head, ';')) : Bool}
      +others = {Defs.free(rest, ';') : Bool}
      %Equal.sym(Bool, Char.is_eq(head, ';'), False{},
        Bools.not_true(Char.is_eq(head, ';'), Bools.left(first, others, plain))) :
        {String.split.fin(head, String.split(rest, ';'), _)
          == [SCon{head, rest}] : List<&2, String>}
      %Equal.sym(List<&2, String>, String.split(rest, ';'), [rest],
        one_piece(rest, Bools.right(first, others, plain))) :
        {String.split.push(head, _) == [SCon{head, rest}] : List<&2, String>}
      {==}

# a name, a `=` and a value are free of what both are
law joined_free:
  for +name: String
  for +value: String
  for +plain: {Defs.free(name, ';') == True{} : Bool}
  for +one: {Defs.free(value, ';') == True{} : Bool}
  {Defs.free(name ++ "=" ++ value, ';') == True{} : Bool}

def joined_free(name, value, plain, one):
  match name:
    case SNil{}:
      one
    case SCon{+head, +rest}:
      +first = {Bool.not(Char.is_eq(head, ';')) : Bool}
      +others = {Defs.free(rest, ';') : Bool}
      %Equal.sym(Bool, Char.is_eq(head, ';'), False{},
        Bools.not_true(Char.is_eq(head, ';'), Bools.left(first, others, plain))) :
        {Bool.and(Bool.not(_), Defs.free(rest ++ "=" ++ value, ';')) == True{}
          : Bool}
      joined_free(rest, value, Bools.right(first, others, plain), one)

# a piece is cut at its first `=`
law cut_named:
  for +name: String
  for +value: String
  for +first: {Defs.free(name, '=') == True{} : Bool}
  {C.cut(name ++ "=" ++ value) == Some{(name, value)} : Maybe<&2, Qs.Kv()>}

def cut_named(name, value, first):
  match name:
    case SNil{}:
      {==}
    case SCon{+head, +rest}:
      +here = {Bool.not(Char.is_eq(head, '=')) : Bool}
      +others = {Defs.free(rest, '=') : Bool}
      %Equal.sym(Bool, Char.is_eq(head, '='), False{},
        Bools.not_true(Char.is_eq(head, '='), Bools.left(here, others, first))) :
        {C.cut.on(_, head, rest ++ "=" ++ value, C.cut(rest ++ "=" ++ value))
          == Some{(SCon{head, rest}, value)} : Maybe<&2, Qs.Kv()>}
      %Equal.sym(Maybe<&2, Qs.Kv()>, C.cut(rest ++ "=" ++ value),
        Some{(rest, value)},
        cut_named(rest, value, Bools.right(here, others, first))) :
        {C.longer(head, _) == Some{(SCon{head, rest}, value)}
          : Maybe<&2, Qs.Kv()>}
      {==}

# and not at all when it has none
law cut_bare:
  for +piece: String
  for +bare: {Defs.free(piece, '=') == True{} : Bool}
  {C.cut(piece) == None{} : Maybe<&2, Qs.Kv()>}

def cut_bare(piece, bare):
  match piece:
    case SNil{}:
      {==}
    case SCon{+head, +rest}:
      +here = {Bool.not(Char.is_eq(head, '=')) : Bool}
      +others = {Defs.free(rest, '=') : Bool}
      %Equal.sym(Bool, Char.is_eq(head, '='), False{},
        Bools.not_true(Char.is_eq(head, '='), Bools.left(here, others, bare))) :
        {C.cut.on(_, head, rest, C.cut(rest)) == None{} : Maybe<&2, Qs.Kv()>}
      %Equal.sym(Maybe<&2, Qs.Kv()>, C.cut(rest), None{},
        cut_bare(rest, Bools.right(here, others, bare))) :
        {C.longer(head, _) == None{} : Maybe<&2, Qs.Kv()>}
      {==}

def Laws.named_piece(name, value, plain, first, one):
  %Equal.sym(List<&2, String>, String.split(name ++ "=" ++ value, ';'),
    [name ++ "=" ++ value],
    one_piece(name ++ "=" ++ value, joined_free(name, value, plain, one))) :
    {C.pieces(_) == [(String.trim(name), String.trim(value))]
      : List<&2, Qs.Kv()>}
  %Equal.sym(Maybe<&2, Qs.Kv()>, C.cut(name ++ "=" ++ value),
    Some{(name, value)}, cut_named(name, value, first)) :
    {C.added(_, Nil{}) == [(String.trim(name), String.trim(value))]
      : List<&2, Qs.Kv()>}
  {==}

def Laws.unnamed_piece(piece, plain, bare):
  %Equal.sym(List<&2, String>, String.split(piece, ';'), [piece],
    one_piece(piece, plain)) :
    {C.pieces(_) == Nil{} : List<&2, Qs.Kv()>}
  %Equal.sym(Maybe<&2, Qs.Kv()>, C.cut(piece), None{}, cut_bare(piece, bare)) :
    {C.added(_, Nil{}) == Nil{} : List<&2, Qs.Kv()>}
  {==}

# one header's before the rest, by whether it is a `Cookie` header
law from_picks:
  for +is_cookie: Bool
  for +value: String
  for +rest: List<&2, Qs.Kv()>
  {C.from(is_cookie, value, rest)
    == Bool.pick(List<&2, Qs.Kv()>, is_cookie,
      List.append(&2, Qs.Kv(), C.pairs(value), rest), rest)
    : List<&2, Qs.Kv()>}

def from_picks(is_cookie, _value, _rest):
  match is_cookie:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.of_each_header(name, value, more):
  from_picks(String.eq(String.to_lower(name), "cookie"), value, C.cookies(more))
