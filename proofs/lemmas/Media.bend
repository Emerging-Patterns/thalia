# What src/media.bend finds in a request's headers is what laws/defs/Media.bend
# says of them.
import Base
import ezhttp@0.61.0.0/src/http.bend as Http
import ../../laws/defs/Media.bend as Defs
import ../../src/input.bend as I
import ../../src/media.bend as M
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/text.bend as Text

# whether a route takes a body
law takes:
  for +inputs: List<&2, I.Input>
  {I.body.any(inputs) == Defs.takes_body(inputs) : Bool}

# by the inputs
def takes(inputs):
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{I.Body{}, _}, _}:
      {==}
    case Con{I.Input{I.Path{}, _}, more}:
      takes(more)
    case Con{I.Input{I.Query{}, _}, more}:
      takes(more)
    case Con{I.Input{I.Header{}, _}, more}:
      takes(more)
    case Con{I.Input{I.Cookie{}, _}, more}:
      takes(more)

# the blanks at the start
law lead:
  for +text: String
  {M.lead(text) == Defs.from_first(text) : String}

# whether this character is one of them
law lead.on:
  for +is_blank: Bool
  for +char: Char
  for +more: String
  for +same: {M.lead(more) == Defs.from_first(more) : String}
  {M.lead.on(is_blank, SCon{char, more}, _u => M.lead(more))
    == Bool.pick(String, is_blank, Defs.from_first(more), SCon{char, more})
    : String}

# by it
def lead.on(is_blank, char, more, same):
  match is_blank:
    case True{}:
      same
    case False{}:
      {==}

# by the characters
def lead(text):
  match text:
    case SNil{}:
      {==}
    case SCon{+char, +more}:
      lead.on(M.blank(char), char, more, lead(more))

# what comes before the parameters
law before:
  for +text: String
  {M.before(text) == Defs.type_part(text) : String}

# whether this character starts them
law before.on:
  for +is_end: Bool
  for +char: Char
  for +more: String
  for +same: {M.before(more) == Defs.type_part(more) : String}
  {M.before.on(is_end, char, _u => M.before(more))
    == Bool.pick(String, is_end, "", SCon{char, Defs.type_part(more)}) : String}

# by it
def before.on(is_end, char, more, same):
  match is_end:
    case True{}:
      {==}
    case False{}:
      Equal.cong(String, String, x => SCon{char, x}, M.before(more),
        Defs.type_part(more), same)

# by the characters
def before(text):
  match text:
    case SNil{}:
      {==}
    case SCon{+char, +more}:
      before.on(Char.is_eq(char, ';'), char, more, before(more))

# the media type a value names, the long way
law essence.long:
  for +value: String
  {String.to_lower(String.reverse(M.lead(String.reverse(M.lead(M.before(value))))))
    == Defs.essence(value) : String}

# by `before` and `lead`
def essence.long(value):
  %before(value) :
    {String.to_lower(String.reverse(M.lead(String.reverse(M.lead(M.before(value))))))
      == String.to_lower(String.reverse(Defs.from_first(
        String.reverse(Defs.from_first(_))))) : String}
  %lead(M.before(value)) :
    {String.to_lower(String.reverse(M.lead(String.reverse(M.lead(M.before(value))))))
      == String.to_lower(String.reverse(Defs.from_first(String.reverse(_))))
      : String}
  %lead(String.reverse(M.lead(M.before(value)))) :
    {String.to_lower(String.reverse(M.lead(String.reverse(M.lead(M.before(value))))))
      == String.to_lower(String.reverse(_)) : String}
  {==}

# and by whether it is the one that is named as it stands
law essence.on:
  for +plain: Bool
  for +value: String
  for +is_plain: {String.eq(value, "application/json") == plain : Bool}
  {M.essence.on(plain, value) == Defs.essence(value) : String}

# by it
def essence.on(plain, value, is_plain):
  match plain:
    case True{}:
      %Equal.sym(String, value, "application/json",
        Text.text_equal(value, "application/json", is_plain)) :
        {"application/json" == Defs.essence(_) : String}
      {==}
    case False{}:
      essence.long(value)

# the media type a value names
law essence:
  for +value: String
  {M.essence(value) == Defs.essence(value) : String}

# by `essence.on`
def essence(value):
  essence.on(String.eq(value, "application/json"), value, {==})

# the rest of two texts is compared when their first characters are the same
law eq_go:
  for +one: String
  for +two: String
  for +same: Bool
  {String.eq.go(one, two, same) == Bool.and(same, String.eq(one, two)) : Bool}

# by whether they are
def eq_go(one, two, same):
  match same:
    case True{}:
      {==}
    case False{}:
      {==}

# a name is handed back as it was, with whether it is the one wanted
law named:
  for +name: String
  for +want: String
  {M.named(name, want) == (name, String.eq(String.to_lower(name), want))
    : String & Bool}

# by the characters of both
def named(name, want):
  match name want:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_, _}:
      {==}
    case SCon{_, _} SNil{}:
      {==}
    case SCon{+char, +rest} SCon{+wanted, +more}:
      %Equal.sym(String & Bool, M.named(rest, more),
        (rest, String.eq(String.to_lower(rest), more)), named(rest, more)) :
        {M.named.step(Char.is_eq(Char.to_lower(char), wanted), char, _)
          == (SCon{char, rest},
            String.eq(String.to_lower(SCon{char, rest}), SCon{wanted, more}))
          : String & Bool}
      %Equal.sym(Bool,
        String.eq.go(String.to_lower(rest), more,
          Char.is_eq(Char.to_lower(char), wanted)),
        Bool.and(Char.is_eq(Char.to_lower(char), wanted),
          String.eq(String.to_lower(rest), more)),
        eq_go(String.to_lower(rest), more,
          Char.is_eq(Char.to_lower(char), wanted))) :
        {(SCon{char, rest}, Bool.and(Char.is_eq(Char.to_lower(char), wanted),
          String.eq(String.to_lower(rest), more))) == (SCon{char, rest}, _)
          : String & Bool}
      {==}

# whether this field is a Content-Type
law sifted.put:
  for +is_type: Bool
  for +name: String
  for +value: String
  for +headers: List<&2, Http.Header>
  for +said: List<&2, String>
  {M.sifted.put(is_type, name, value, (headers, said))
    == (Http.H{name, value} <> headers,
      Bool.pick(List<&2, String>, is_type, Defs.essence(value) <> said, said))
    : List<&2, Http.Header> & List<&2, String>}

# by it
def sifted.put(is_type, name, value, headers, said):
  match is_type:
    case True{}:
      %essence(value) :
        {(Http.H{name, value} <> headers, M.essence(value) <> said)
          == (Http.H{name, value} <> headers, _ <> said)
          : List<&2, Http.Header> & List<&2, String>}
      {==}
    case False{}:
      {==}

# the headers come back as they were, with the types of their fields
law sifted:
  for +headers: List<&2, Http.Header>
  {M.sifted(headers) == (headers, Defs.types(headers))
    : List<&2, Http.Header> & List<&2, String>}

# by the headers
def sifted(headers):
  match headers:
    case Nil{}:
      {==}
    case Con{Http.H{+name, +value}, +more}:
      %Equal.sym(String & Bool, M.named(name, "content-type"),
        (name, String.eq(String.to_lower(name), "content-type")),
        named(name, "content-type")) :
        {M.sifted.on(_, value, M.sifted(more))
          == (headers, Defs.types(headers))
          : List<&2, Http.Header> & List<&2, String>}
      %Equal.sym(List<&2, Http.Header> & List<&2, String>, M.sifted(more),
        (more, Defs.types(more)), sifted(more)) :
        {M.sifted.put(String.eq(String.to_lower(name), "content-type"), name,
          value, _) == (Http.H{name, value} <> more,
            Bool.pick(List<&2, String>,
              String.eq(String.to_lower(name), "content-type"),
              Defs.essence(value) <> Defs.types(more), Defs.types(more)))
          : List<&2, Http.Header> & List<&2, String>}
      sifted.put(String.eq(String.to_lower(name), "content-type"), name, value,
        more, Defs.types(more))

# whether all are one
law agree:
  for +first: String
  for +more: List<&2, String>
  {M.agree(first, more) == Defs.all_are(first, more) : Bool}

# by the others
def agree(first, more):
  match more:
    case Nil{}:
      {==}
    case Con{+next, +more}:
      Equal.cong(Bool, Bool, x => Bool.and(String.eq(next, first), x),
        M.agree(first, more), Defs.all_are(first, more), agree(first, more))

# whether the types are JSON's
law accepted:
  for +found: List<&2, String>
  {M.accepted(found) == Defs.names_json(found) : Bool}

# by whether there is one
def accepted(found):
  match found:
    case Nil{}:
      {==}
    case Con{+first, +more}:
      Equal.cong(Bool, Bool, x => Bool.and(M.json(first), x),
        M.agree(first, more), Defs.all_are(first, more), agree(first, more))

# the headers come back, with whether they refuse a body that isn't empty
law empty:
  for +is_empty: Bool
  for +headers: List<&2, Http.Header>
  {M.checked.on(is_empty, headers)
    == (headers, Bool.and(Bool.not(is_empty), Bool.not(Defs.labelled(headers))))
    : List<&2, Http.Header> & Bool}

# by it
def empty(is_empty, headers):
  match is_empty:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(List<&2, Http.Header> & List<&2, String>, M.sifted(headers),
        (headers, Defs.types(headers)), sifted(headers)) :
        {M.verdict(_) == (headers, Bool.not(Defs.labelled(headers)))
          : List<&2, Http.Header> & Bool}
      %Equal.sym(Bool, M.accepted(Defs.types(headers)),
        Defs.names_json(Defs.types(headers)), accepted(Defs.types(headers))) :
        {(headers, Bool.not(_)) == (headers, Bool.not(Defs.labelled(headers)))
          : List<&2, Http.Header> & Bool}
      {==}

# and so whether a route takes a body
law took:
  for +has: Bool
  for +len: U32
  for +headers: List<&2, Http.Header>
  {M.checked(has, len, headers)
    == (headers, Bool.and(has, Bool.and(Bool.not(U32.is_zero(len)),
      Bool.not(Defs.labelled(headers))))) : List<&2, Http.Header> & Bool}

# by it
def took(has, len, headers):
  match has:
    case True{}:
      empty(U32.is_zero(len), headers)
    case False{}:
      {==}

# so what is decided is what is said
law same:
  for +inputs: List<&2, I.Input>
  for +len: U32
  for +headers: List<&2, Http.Header>
  {M.checked(I.body.any(inputs), len, headers)
    == (headers, Defs.refused(inputs, len, headers))
    : List<&2, Http.Header> & Bool}

# by `takes` and `took`
def same(inputs, len, headers):
  %takes(inputs) :
    {M.checked(I.body.any(inputs), len, headers)
      == (headers, Bool.and(_, Bool.and(Bool.not(U32.is_zero(len)),
        Bool.not(Defs.labelled(headers))))) : List<&2, Http.Header> & Bool}
  took(I.body.any(inputs), len, headers)
