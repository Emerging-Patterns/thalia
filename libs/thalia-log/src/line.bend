# The line that the log has for a request.
import Base
import ezhttp@0.45.0.0/src/http.bend as Http
import ezhttp@0.45.0.0/src/qs.bend as Qs

# --- what is escaped ---

# whether a character is written as it is: visible ASCII but the backslash
def visible(ch: Char) -> Bool:
  match ch:
    case Chr{+cp}:
      Bool.and(Bool.not(Char.is_eq(Chr{cp}, ' ')),
        Bool.and(Bool.and(U32.is_lt(31, cp), U32.is_lt(cp, 127)),
          Bool.not(Char.is_eq(Chr{cp}, '\\'))))

# the hex digit of four bits, the lowest first
def digit(a: Bool, b: Bool, c: Bool, d: Bool) -> Char:
  match a b c d:
    case False{} False{} False{} False{}:
      '0'
    case True{} False{} False{} False{}:
      '1'
    case False{} True{} False{} False{}:
      '2'
    case True{} True{} False{} False{}:
      '3'
    case False{} False{} True{} False{}:
      '4'
    case True{} False{} True{} False{}:
      '5'
    case False{} True{} True{} False{}:
      '6'
    case True{} True{} True{} False{}:
      '7'
    case False{} False{} False{} True{}:
      '8'
    case True{} False{} False{} True{}:
      '9'
    case False{} True{} False{} True{}:
      'A'
    case True{} True{} False{} True{}:
      'B'
    case False{} False{} True{} True{}:
      'C'
    case True{} False{} True{} True{}:
      'D'
    case False{} True{} True{} True{}:
      'E'
    case True{} True{} True{} True{}:
      'F'

# the hex digit of the lowest four bits of a number
def hex(num: U32) -> Char:
  match num:
    case U32{WCon{a, WCon{b, WCon{c, WCon{d, _}}}}}:
      digit(a, b, c, d)

# the hex digits of the lowest `count` times four bits, before `more`
def digits(count: Nat, +num: U32, more: String) -> String:
  match count:
    case 0n:
      more
    case 1n+rest:
      digits(rest, U32.shrn(num, 4n), SCon{hex(num), more})

# `\xHH` for a number that two digits hold, `\UHHHHHHHH` for any other
def code.as(short: Bool, cp: U32, more: String) -> String:
  match short:
    case True{}:
      SCon{'\\', SCon{'x', digits(2n, cp, more)}}
    case False{}:
      SCon{'\\', SCon{'U', digits(8n, cp, more)}}

# a character's number, escaped, before `more`
def code(+cp: U32, more: String) -> String:
  code.as(U32.is_lt(cp, 256), cp, more)

# a character before `more`, escaped unless it is visible
def escape.one(seen: Bool, ch: Char, more: String) -> String:
  match seen:
    case True{}:
      SCon{ch, more}
    case False{}:
      code(Char.to_u32(ch), more)

# a text with every character that isn't visible ASCII escaped
def escape(txt: String) -> String:
  match txt:
    case SNil{}:
      ""
    case SCon{+ch, more}:
      escape.one(visible(ch), ch, escape(more))

# --- the line ---

# the method of a request, `-` for one that couldn't be read
def method(asked: Http.Request) -> String:
  match asked:
    case Http.Bad{_}:
      "-"
    case Http.Request{verb, _, _, _}:
      verb

# the path of a request, without its query, `-` for one that couldn't be read
def path(asked: Http.Request) -> String:
  match asked:
    case Http.Bad{_}:
      "-"
    case Http.Request{_, target, _, _}:
      Qs.target.path(target)

# `GET /greet/bend 200 3ms`. The numbers are escaped too, which changes no
# digit, so that the laws of a line rest on nothing of how Base shows them
def line(+asked: Http.Request, status: U32, ms: Nat) -> String:
  escape(method(asked)) ++ SCon{' ', escape(path(asked))
    ++ SCon{' ', escape(U32.show(status))
    ++ SCon{' ', escape(Nat.show(ms)) ++ "ms"}}}
