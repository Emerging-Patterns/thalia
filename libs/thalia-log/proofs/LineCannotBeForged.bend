# proofs of laws/LineCannotBeForged.bend
import Base
import ezhttp@0.47.0.0/src/http.bend as Http
import ../laws/LineCannotBeForged.bend as Laws
import ../laws/defs/Text.bend as Text
import ../src/line.bend as Line

# whether a text before `rest` adds neither an unprintable character nor a blank
def Clean(txt: String, rest: String) -> Type:
  {Text.plain(txt ++ rest) == Text.plain(rest) : Bool}

# whether two texts have as many blanks
def Even(txt: String, rest: String) -> Type:
  {Text.blanks(txt) == Text.blanks(rest) : Nat}

law digit_printable:
  for a: Bool
  for b: Bool
  for c: Bool
  for d: Bool
  {Text.printable(Line.digit(a, b, c, d)) == True{} : Bool}

def digit_printable(a, b, c, d):
  match a b c d:
    case False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{}:
      {==}

law hex_printable:
  for +num: U32
  {Text.printable(Line.hex(num)) == True{} : Bool}

def hex_printable(num):
  match num:
    case U32{WCon{a, WCon{b, WCon{c, WCon{d, _}}}}}:
      digit_printable(a, b, c, d)

law digit_not_blank:
  for a: Bool
  for b: Bool
  for c: Bool
  for d: Bool
  {Char.is_eq(Line.digit(a, b, c, d), ' ') == False{} : Bool}

def digit_not_blank(a, b, c, d):
  match a b c d:
    case False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{}:
      {==}

law hex_not_blank:
  for +num: U32
  {Char.is_eq(Line.hex(num), ' ') == False{} : Bool}

def hex_not_blank(num):
  match num:
    case U32{WCon{a, WCon{b, WCon{c, WCon{d, _}}}}}:
      digit_not_blank(a, b, c, d)

law digits_plain:
  for count: Nat
  for +num: U32
  for +more: String
  for +rest: String
  {Text.plain(Line.digits(count, num, more) ++ rest)
    == Text.plain(more ++ rest) : Bool}

def digits_plain(count, num, more, rest):
  match count:
    case 0n:
      {==}
    case 1n+less:
      %Equal.sym(Bool,
        Text.plain(Line.digits(less, U32.shrn(num, 4n),
          SCon{Line.hex(num), more}) ++ rest),
        Text.plain(SCon{Line.hex(num), more} ++ rest),
        digits_plain(less, U32.shrn(num, 4n), SCon{Line.hex(num), more},
          rest)) :
        {_ == Text.plain(more ++ rest) : Bool}
      %Equal.sym(Bool, Text.printable(Line.hex(num)), True{},
        hex_printable(num)) :
        {Bool.and(_, Text.plain(more ++ rest)) == Text.plain(more ++ rest)
          : Bool}
      {==}

law digits_blanks:
  for count: Nat
  for +num: U32
  for +more: String
  for +rest: String
  {Text.blanks(Line.digits(count, num, more) ++ rest)
    == Text.blanks(more ++ rest) : Nat}

def digits_blanks(count, num, more, rest):
  match count:
    case 0n:
      {==}
    case 1n+less:
      %Equal.sym(Nat,
        Text.blanks(Line.digits(less, U32.shrn(num, 4n),
          SCon{Line.hex(num), more}) ++ rest),
        Text.blanks(SCon{Line.hex(num), more} ++ rest),
        digits_blanks(less, U32.shrn(num, 4n), SCon{Line.hex(num), more},
          rest)) :
        {_ == Text.blanks(more ++ rest) : Nat}
      %Equal.sym(Bool, Char.is_eq(Line.hex(num), ' '), False{},
        hex_not_blank(num)) :
        {Text.counted(_, Text.blanks(more ++ rest))
          == Text.blanks(more ++ rest) : Nat}
      {==}

law code_plain:
  for short: Bool
  for +cp: U32
  for +more: String
  for +rest: String
  {Text.plain(Line.code.as(short, cp, more) ++ rest)
    == Text.plain(more ++ rest) : Bool}

def code_plain(short, cp, more, rest):
  match short:
    case True{}:
      digits_plain(2n, cp, more, rest)
    case False{}:
      digits_plain(8n, cp, more, rest)

law code_blanks:
  for short: Bool
  for +cp: U32
  for +more: String
  for +rest: String
  {Text.blanks(Line.code.as(short, cp, more) ++ rest)
    == Text.blanks(more ++ rest) : Nat}

def code_blanks(short, cp, more, rest):
  match short:
    case True{}:
      digits_blanks(2n, cp, more, rest)
    case False{}:
      digits_blanks(8n, cp, more, rest)

# no False is True
def impossible(hh: {False{} == True{} : Bool}) -> Empty:
  %hh : Bool.pick(Type, _, Empty, Unit)
  Unit{}

# a character that is written as it is, taken apart: not a blank, and printable
law seen_plain:
  for blank: Bool
  for low: Bool
  for high: Bool
  for slash: Bool
  for +rest: Bool
  for seen: {Bool.and(Bool.not(blank), Bool.and(Bool.and(low, high),
    Bool.not(slash))) == True{} : Bool}
  {Bool.and(Bool.and(low, high), rest) == rest : Bool}

def seen_plain(blank, low, high, slash, rest, seen):
  match blank low high slash:
    case False{} True{} True{} False{}:
      {==}
    case True{} _ _ _:
      Empty.absurd({Bool.and(Bool.and(low, high), rest) == rest : Bool},
        impossible(seen))
    case False{} False{} _ _:
      Empty.absurd({False{} == rest : Bool}, impossible(seen))
    case False{} True{} False{} _:
      Empty.absurd({False{} == rest : Bool}, impossible(seen))
    case False{} True{} True{} True{}:
      Empty.absurd({rest == rest : Bool}, impossible(seen))

law seen_not_blank:
  for blank: Bool
  for -other: Bool
  for seen: {Bool.and(Bool.not(blank), other) == True{} : Bool}
  {blank == False{} : Bool}

def seen_not_blank(blank, other, seen):
  match blank:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, impossible(seen))

law one_plain:
  for seen: Bool
  for +ch: Char
  for +more: String
  for +rest: String
  for was: {Line.visible(ch) == seen : Bool}
  {Text.plain(Line.escape.one(seen, ch, more) ++ rest)
    == Text.plain(more ++ rest) : Bool}

def one_plain(seen, ch, more, rest, was):
  match seen ch:
    case True{} Chr{+cp}:
      seen_plain(U32.is_eq(cp, 32), U32.is_lt(31, cp), U32.is_lt(cp, 127),
        U32.is_eq(cp, 92), Text.plain(more ++ rest), was)
    case False{} Chr{+cp}:
      code_plain(U32.is_lt(cp, 256), cp, more, rest)

law one_blanks:
  for seen: Bool
  for +ch: Char
  for +more: String
  for +rest: String
  for was: {Line.visible(ch) == seen : Bool}
  {Text.blanks(Line.escape.one(seen, ch, more) ++ rest)
    == Text.blanks(more ++ rest) : Nat}

def one_blanks(seen, ch, more, rest, was):
  match seen ch:
    case True{} Chr{+cp}:
      %Equal.sym(Bool, U32.is_eq(cp, 32), False{},
        seen_not_blank(U32.is_eq(cp, 32),
          Bool.and(Bool.and(U32.is_lt(31, cp), U32.is_lt(cp, 127)),
            Bool.not(U32.is_eq(cp, 92))), was)) :
        {Text.counted(_, Text.blanks(more ++ rest))
          == Text.blanks(more ++ rest) : Nat}
      {==}
    case False{} Chr{+cp}:
      code_blanks(U32.is_lt(cp, 256), cp, more, rest)

# an escaped text adds nothing unprintable
law escape_plain:
  for txt: String
  for +rest: String
  {Text.plain(Line.escape(txt) ++ rest) == Text.plain(rest) : Bool}

def escape_plain(txt, rest):
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      %Equal.sym(Bool,
        Text.plain(Line.escape.one(Line.visible(ch), ch, Line.escape(more))
          ++ rest),
        Text.plain(Line.escape(more) ++ rest),
        one_plain(Line.visible(ch), ch, Line.escape(more), rest, {==})) :
        {_ == Text.plain(rest) : Bool}
      escape_plain(more, rest)

# nor a blank
law escape_blanks:
  for txt: String
  for +rest: String
  {Text.blanks(Line.escape(txt) ++ rest) == Text.blanks(rest) : Nat}

def escape_blanks(txt, rest):
  match txt:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      %Equal.sym(Nat,
        Text.blanks(Line.escape.one(Line.visible(ch), ch, Line.escape(more))
          ++ rest),
        Text.blanks(Line.escape(more) ++ rest),
        one_blanks(Line.visible(ch), ch, Line.escape(more), rest, {==})) :
        {_ == Text.blanks(rest) : Nat}
      escape_blanks(more, rest)

# what is after the method and its blank
def after.method(asked: Http.Request, status: U32, ms: Nat) -> String:
  Line.escape(Line.path(asked)) ++ SCon{' ',
    Line.escape(U32.show(status)) ++ SCon{' ',
    Line.escape(Nat.show(ms)) ++ "ms"}}

def Laws.no_control(asked, status, ms):
  +last = Line.escape(Nat.show(ms)) ++ "ms"
  +third = Line.escape(U32.show(status)) ++ SCon{' ', last}
  %Equal.sym(Bool,
    Text.plain(Line.escape(Line.method(asked))
      ++ SCon{' ', after.method(asked, status, ms)}),
    Text.plain(SCon{' ', after.method(asked, status, ms)}),
    escape_plain(Line.method(asked),
      SCon{' ', after.method(asked, status, ms)})) :
    {_ == True{} : Bool}
  %Equal.sym(Bool,
    Text.plain(Line.escape(Line.path(asked)) ++ SCon{' ', third}),
    Text.plain(SCon{' ', third}),
    escape_plain(Line.path(asked), SCon{' ', third})) :
    {_ == True{} : Bool}
  %Equal.sym(Bool,
    Text.plain(Line.escape(U32.show(status)) ++ SCon{' ', last}),
    Text.plain(SCon{' ', last}),
    escape_plain(U32.show(status), SCon{' ', last})) :
    {_ == True{} : Bool}
  %Equal.sym(Bool, Text.plain(Line.escape(Nat.show(ms)) ++ "ms"),
    Text.plain("ms"), escape_plain(Nat.show(ms), "ms")) :
    {_ == True{} : Bool}
  {==}

def Laws.four_fields(asked, status, ms):
  +last = Line.escape(Nat.show(ms)) ++ "ms"
  +third = Line.escape(U32.show(status)) ++ SCon{' ', last}
  %Equal.sym(Nat,
    Text.blanks(Line.escape(Line.method(asked))
      ++ SCon{' ', after.method(asked, status, ms)}),
    Text.blanks(SCon{' ', after.method(asked, status, ms)}),
    escape_blanks(Line.method(asked),
      SCon{' ', after.method(asked, status, ms)})) :
    {_ == 3n : Nat}
  %Equal.sym(Nat,
    Text.blanks(Line.escape(Line.path(asked)) ++ SCon{' ', third}),
    Text.blanks(SCon{' ', third}),
    escape_blanks(Line.path(asked), SCon{' ', third})) :
    {1n+_ == 3n : Nat}
  %Equal.sym(Nat,
    Text.blanks(Line.escape(U32.show(status)) ++ SCon{' ', last}),
    Text.blanks(SCon{' ', last}),
    escape_blanks(U32.show(status), SCon{' ', last})) :
    {2n+_ == 3n : Nat}
  %Equal.sym(Nat, Text.blanks(Line.escape(Nat.show(ms)) ++ "ms"),
    Text.blanks("ms"), escape_blanks(Nat.show(ms), "ms")) :
    {3n+_ == 3n : Nat}
  {==}

def Laws.visible_kept(ch, more, seen):
  %Equal.sym(Bool, Line.visible(ch), True{}, seen) :
    {Line.escape.one(_, ch, Line.escape(more)) == SCon{ch, Line.escape(more)}
      : String}
  {==}

def Laws.other_escaped(ch, more, unseen):
  %Equal.sym(Bool, Line.visible(ch), False{}, unseen) :
    {Line.escape.one(_, ch, Line.escape(more))
      == Line.code(Char.to_u32(ch), Line.escape(more)) : String}
  {==}
