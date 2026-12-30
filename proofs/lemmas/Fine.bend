# that a yes of src/declared.bend's `fine`, which makes no list, is sure: then
# nothing of `checks` is wrong, so that `trouble` is what it has always been,
# the first of those that are
import Base
import 0xb06a19d9062fe92fc63425765ec216e8/src/shape.bend as S
import 0xb06a19d9062fe92fc63425765ec216e8/src/declared.bend as Shapes
import 0xb06a19d9062fe92fc63425765ec216e8/src/facts/bools.bend as Bools
import 0xb06a19d9062fe92fc63425765ec216e8/src/facts/defs/schemas.bend as Names
import 0xb06a19d9062fe92fc63425765ec216e8/src/facts/text.bend as Text
import ../../src/input.bend as I
import ../../src/declared.bend as Declared

# --- text ---

# a text with no brace has neither of them
law clean_opens:
  for +text: String
  for +clean: {Declared.clean(text) == True{} : Bool}
  {String.contains(text, "{") == False{} : Bool}

def clean_opens(text, clean):
  match text:
    case SNil{}:
      {==}
    case SCon{+char, +more}:
      +open = {Bool.not(Char.is_eq(char, '{')) : Bool}
      +others = {Bool.and(Bool.not(Char.is_eq(char, '}')), Declared.clean(more))
        : Bool}
      %Equal.sym(Bool, Char.is_eq(char, '{'), False{},
        Bools.not_true(Char.is_eq(char, '{'), Bools.left(open, others, clean))) :
        {String.contains.if(more, "{", String.contains.pre("", more, _))
          == False{} : Bool}
      clean_opens(more, Bools.right(Bool.not(Char.is_eq(char, '}')),
        Declared.clean(more), Bools.right(open, others, clean)))

law clean_closes:
  for +text: String
  for +clean: {Declared.clean(text) == True{} : Bool}
  {String.contains(text, "}") == False{} : Bool}

def clean_closes(text, clean):
  match text:
    case SNil{}:
      {==}
    case SCon{+char, +more}:
      +open = {Bool.not(Char.is_eq(char, '{')) : Bool}
      +shut = {Bool.not(Char.is_eq(char, '}')) : Bool}
      +others = {Bool.and(shut, Declared.clean(more)) : Bool}
      +last = Bools.right(open, others, clean)
      %Equal.sym(Bool, Char.is_eq(char, '}'), False{},
        Bools.not_true(Char.is_eq(char, '}'),
          Bools.left(shut, Declared.clean(more), last))) :
        {String.contains.if(more, "}", String.contains.pre("", more, _))
          == False{} : Bool}
      clean_closes(more, Bools.right(shut, Declared.clean(more), last))

# so it is plain
law clean_plain:
  for +text: String
  for +clean: {Declared.clean(text) == True{} : Bool}
  {Declared.plain(text) == True{} : Bool}

def clean_plain(text, clean):
  %Equal.sym(Bool, String.contains(text, "{"), False{},
    clean_opens(text, clean)) :
    {Bool.not(Bool.or(_, String.contains(text, "}"))) == True{} : Bool}
  %Equal.sym(Bool, String.contains(text, "}"), False{},
    clean_closes(text, clean)) :
    {Bool.not(_) == True{} : Bool}
  {==}

# --- a name and its braces ---

# counting from one more is one more
law len_step:
  for +text: String
  for +count: Nat
  {String.ends_with.len(text, 1n+count)
    == 1n+String.ends_with.len(text, count) : Nat}

def len_step(text, count):
  match text:
    case SNil{}:
      {==}
    case SCon{_, +more}:
      len_step(more, 1n+count)

# the length of a name and its `}`, as ends_with counts it
law len_close:
  for +name: String
  {String.ends_with.len(String.append(name, "}"), 0n)
    == 1n+String.ends_with.len(name, 0n) : Nat}

def len_close(name):
  match name:
    case SNil{}:
      {==}
    case SCon{_, +more}:
      %Equal.sym(Nat, String.ends_with.len(String.append(more, "}"), 1n),
        1n+String.ends_with.len(String.append(more, "}"), 0n),
        len_step(String.append(more, "}"), 0n)) :
        {_ == 1n+String.ends_with.len(more, 1n) : Nat}
      %Equal.sym(Nat, String.ends_with.len(String.append(more, "}"), 0n),
        1n+String.ends_with.len(more, 0n), len_close(more)) :
        {1n+_ == 1n+String.ends_with.len(more, 1n) : Nat}
      %Equal.sym(Nat, String.ends_with.len(more, 1n),
        1n+String.ends_with.len(more, 0n), len_step(more, 0n)) :
        {2n+String.ends_with.len(more, 0n) == 1n+_ : Nat}
      {==}

# dropping a name leaves its `}`
law drop_close:
  for +name: String
  {String.drop(String.append(name, "}"), String.ends_with.len(name, 0n))
    == "}" : String}

def drop_close(name):
  match name:
    case SNil{}:
      {==}
    case SCon{+char, +more}:
      %Equal.sym(Nat, String.ends_with.len(more, 1n),
        1n+String.ends_with.len(more, 0n), len_step(more, 0n)) :
        {String.drop(SCon{char, String.append(more, "}")}, _) == "}" : String}
      drop_close(more)

# so what has them ends with a `}`
law closes:
  for +char: Char
  for +name: String
  {String.ends_with(SCon{char, String.append(name, "}")}, "}") == True{}
    : Bool}

def closes(char, name):
  %Equal.sym(Nat, String.ends_with.len(String.append(name, "}"), 1n),
    1n+String.ends_with.len(String.append(name, "}"), 0n),
    len_step(String.append(name, "}"), 0n)) :
    {String.eq(String.drop(SCon{char, String.append(name, "}")},
      Nat.sub(_, 1n)), "}") == True{} : Bool}
  %Equal.sym(Nat, String.ends_with.len(String.append(name, "}"), 0n),
    1n+String.ends_with.len(name, 0n), len_close(name)) :
    {String.eq(String.drop(SCon{char, String.append(name, "}")},
      Nat.sub(1n+_, 1n)), "}") == True{} : Bool}
  %Equal.sym(String,
    String.drop(String.append(name, "}"), String.ends_with.len(name, 0n)), "}",
    drop_close(name)) :
    {String.eq(_, "}") == True{} : Bool}
  {==}

law drop_none:
  for +text: String
  {String.drop(text, 0n) == text : String}

def drop_none(text):
  match text:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

law sub_none:
  for +count: Nat
  {Nat.sub(count, 0n) == count : Nat}

def sub_none(count):
  match count:
    case 0n:
      {==}
    case 1n+_:
      {==}

law length_close:
  for +name: String
  {String.length(String.append(name, "}")) == 1n+String.length(name) : Nat}

def length_close(name):
  match name:
    case SNil{}:
      {==}
    case SCon{_, +more}:
      %Equal.sym(Nat, String.length(String.append(more, "}")),
        1n+String.length(more), length_close(more)) :
        {1n+_ == 2n+String.length(more) : Nat}
      {==}

law take_close:
  for +name: String
  {String.take(String.append(name, "}"), String.length(name)) == name : String}

def take_close(name):
  match name:
    case SNil{}:
      {==}
    case SCon{+char, +more}:
      %Equal.sym(String,
        String.take(String.append(more, "}"), String.length(more)), more,
        take_close(more)) :
        {SCon{char, _} == SCon{char, more} : String}
      {==}

# the name between them is the input's
law named:
  for +char: Char
  for +name: String
  {Declared.slot(SCon{char, String.append(name, "}")}) == name : String}

def named(char, name):
  %Equal.sym(String, String.drop(String.append(name, "}"), 0n),
    String.append(name, "}"), drop_none(String.append(name, "}"))) :
    {String.take(_, Nat.sub(1n+String.length(String.append(name, "}")), 2n))
      == name : String}
  %Equal.sym(Nat, String.length(String.append(name, "}")),
    1n+String.length(name), length_close(name)) :
    {String.take(String.append(name, "}"), Nat.sub(1n+_, 2n)) == name : String}
  %Equal.sym(Nat, Nat.sub(String.length(name), 0n), String.length(name),
    sub_none(String.length(name))) :
    {String.take(String.append(name, "}"), _) == name : String}
  take_close(name)

# --- what a part is ---

# whether it is a name
def is_name(part: Declared.Part) -> Bool:
  match part:
    case Declared.Slot{_}:
      True{}
    case _:
      False{}

# whether it is text
def is_text(part: Declared.Part) -> Bool:
  match part:
    case Declared.Lit{}:
      True{}
    case _:
      False{}

# the name it is
def name_of(part: Declared.Part) -> String:
  match part:
    case Declared.Slot{name}:
      name
    case _:
      ""

# a part that is no name is not the one of a name
law not_named:
  for +part: Declared.Part
  for +name: String
  for +no: {is_name(part) == False{} : Bool}
  for +got: {part == Declared.Slot{name} : Declared.Part}
  Empty

def not_named(part, name, no, got):
  Bools.absurd(Equal.trans(Bool, True{}, is_name(part), False{},
    Equal.cong(Declared.Part, Bool, p => is_name(p), Declared.Slot{name}, part,
      Equal.sym(Declared.Part, part, Declared.Slot{name}, got)), no))

# the name a part was given is that of what comes before its `}`, with the
# character before it
law inner.kept:
  for part: Declared.Part
  for +char: Char
  for +rest: String
  for +name: String
  for +got: {Declared.kept(char, part) == Declared.Slot{name} : Declared.Part}
  for ih: @+most: String -> @+was: {part == Declared.Slot{most}
    : Declared.Part} -> {rest == String.append(most, "}") : String}
  {SCon{char, rest} == String.append(name, "}") : String}

def inner.kept(part, char, rest, name, got, ih):
  match part:
    case Declared.Slot{+most}:
      %Equal.cong(Declared.Part, String, p => name_of(p),
        Declared.Slot{SCon{char, most}}, Declared.Slot{name}, got) :
        {SCon{char, rest} == String.append(_, "}") : String}
      %Equal.sym(String, rest, String.append(most, "}"), ih(most)({==})) :
        {SCon{char, _} == SCon{char, String.append(most, "}")} : String}
      {==}
    case Declared.Lit{}:
      Empty.absurd({SCon{char, rest} == String.append(name, "}") : String},
        not_named(Declared.Bad{}, name, {==}, got))
    case Declared.Bad{}:
      Empty.absurd({SCon{char, rest} == String.append(name, "}") : String},
        not_named(Declared.Bad{}, name, {==}, got))

# and it has no brace, when that before it has none
law inner.kept_clean:
  for part: Declared.Part
  for +char: Char
  for +name: String
  for +open: {Char.is_eq(char, '{') == False{} : Bool}
  for +shut: {Char.is_eq(char, '}') == False{} : Bool}
  for +got: {Declared.kept(char, part) == Declared.Slot{name} : Declared.Part}
  for ih: @+most: String -> @+was: {part == Declared.Slot{most}
    : Declared.Part} -> {Declared.clean(most) == True{} : Bool}
  {Declared.clean(name) == True{} : Bool}

def inner.kept_clean(part, char, name, open, shut, got, ih):
  match part:
    case Declared.Slot{+most}:
      %Equal.cong(Declared.Part, String, p => name_of(p),
        Declared.Slot{SCon{char, most}}, Declared.Slot{name}, got) :
        {Declared.clean(_) == True{} : Bool}
      %Equal.sym(Bool, Char.is_eq(char, '{'), False{}, open) :
        {Bool.and(Bool.not(_), Bool.and(Bool.not(Char.is_eq(char, '}')),
          Declared.clean(most))) == True{} : Bool}
      %Equal.sym(Bool, Char.is_eq(char, '}'), False{}, shut) :
        {Bool.and(Bool.not(_), Declared.clean(most)) == True{} : Bool}
      ih(most)({==})
    case Declared.Lit{}:
      Empty.absurd({Declared.clean(name) == True{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))
    case Declared.Bad{}:
      Empty.absurd({Declared.clean(name) == True{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))

# what follows a `{`, by its first character
law inner.at:
  for +rest: String
  for close: Bool
  for open: Bool
  for +char: Char
  for +name: String
  for +shut: {Char.is_eq(char, '}') == close : Bool}
  for +got: {Declared.inner(SCon{char, rest}, close, open)
    == Declared.Slot{name} : Declared.Part}
  for ih: @+most: String -> @+was: {Declared.inner(rest,
    Declared.opens(rest, '}'), Declared.opens(rest, '{'))
    == Declared.Slot{most} : Declared.Part} ->
    {rest == String.append(most, "}") : String}
  {SCon{char, rest} == String.append(name, "}") : String}

def inner.at(rest, close, open, char, name, shut, got, ih):
  match rest close open:
    case SNil{} True{} False{}:
      %Equal.cong(Declared.Part, String, p => name_of(p), Declared.Slot{""},
        Declared.Slot{name}, got) :
        {SCon{char, ""} == String.append(_, "}") : String}
      %Equal.sym(Char, char, '}', Text.char_equal(char, '}', shut)) :
        {SCon{_, ""} == "}" : String}
      {==}
    case SNil{} True{} True{}:
      Empty.absurd({SCon{char, ""} == String.append(name, "}") : String},
        not_named(Declared.Bad{}, name, {==}, got))
    case SNil{} False{} True{}:
      Empty.absurd({SCon{char, ""} == String.append(name, "}") : String},
        not_named(Declared.Bad{}, name, {==}, got))
    case SNil{} False{} False{}:
      Empty.absurd({SCon{char, ""} == String.append(name, "}") : String},
        not_named(Declared.Bad{}, name, {==}, got))
    case SCon{+next, +more} False{} False{}:
      inner.kept(Declared.inner(SCon{next, more}, Char.is_eq(next, '}'),
        Char.is_eq(next, '{')), char, SCon{next, more}, name, got, ih)
    case SCon{+next, +more} True{} _:
      Empty.absurd({SCon{char, SCon{next, more}} == String.append(name, "}")
        : String}, not_named(Declared.Bad{}, name, {==}, got))
    case SCon{+next, +more} False{} True{}:
      Empty.absurd({SCon{char, SCon{next, more}} == String.append(name, "}")
        : String}, not_named(Declared.Bad{}, name, {==}, got))

# so what `inner` takes is a name and a `}`
law inner_is:
  for +text: String
  for +name: String
  for +got: {Declared.inner(text, Declared.opens(text, '}'),
    Declared.opens(text, '{')) == Declared.Slot{name} : Declared.Part}
  {text == String.append(name, "}") : String}

def inner_is(text, name, got):
  match text:
    case SNil{}:
      Empty.absurd({"" == String.append(name, "}") : String},
        not_named(Declared.Bad{}, name, {==}, got))
    case SCon{+char, +rest}:
      inner.at(rest, Char.is_eq(char, '}'), Char.is_eq(char, '{'), char, name,
        {==}, got, most => was => inner_is(rest, most, was))

law inner.clean_at:
  for +rest: String
  for close: Bool
  for open: Bool
  for +char: Char
  for +name: String
  for +shut: {Char.is_eq(char, '}') == close : Bool}
  for +opened: {Char.is_eq(char, '{') == open : Bool}
  for +got: {Declared.inner(SCon{char, rest}, close, open)
    == Declared.Slot{name} : Declared.Part}
  for ih: @+most: String -> @+was: {Declared.inner(rest,
    Declared.opens(rest, '}'), Declared.opens(rest, '{'))
    == Declared.Slot{most} : Declared.Part} ->
    {Declared.clean(most) == True{} : Bool}
  {Declared.clean(name) == True{} : Bool}

def inner.clean_at(rest, close, open, char, name, shut, opened, got, ih):
  match rest close open:
    case SNil{} True{} False{}:
      %Equal.cong(Declared.Part, String, p => name_of(p), Declared.Slot{""},
        Declared.Slot{name}, got) :
        {Declared.clean(_) == True{} : Bool}
      {==}
    case SNil{} True{} True{}:
      Empty.absurd({Declared.clean(name) == True{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))
    case SNil{} False{} True{}:
      Empty.absurd({Declared.clean(name) == True{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))
    case SNil{} False{} False{}:
      Empty.absurd({Declared.clean(name) == True{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))
    case SCon{+next, +more} False{} False{}:
      inner.kept_clean(Declared.inner(SCon{next, more}, Char.is_eq(next, '}'),
        Char.is_eq(next, '{')), char, name, opened, shut, got, ih)
    case SCon{+next, +more} True{} _:
      Empty.absurd({Declared.clean(name) == True{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))
    case SCon{+next, +more} False{} True{}:
      Empty.absurd({Declared.clean(name) == True{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))

# and the name has no brace
law inner_clean:
  for +text: String
  for +name: String
  for +got: {Declared.inner(text, Declared.opens(text, '}'),
    Declared.opens(text, '{')) == Declared.Slot{name} : Declared.Part}
  {Declared.clean(name) == True{} : Bool}

def inner_clean(text, name, got):
  match text:
    case SNil{}:
      Empty.absurd({Declared.clean(name) == True{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))
    case SCon{+char, +rest}:
      inner.clean_at(rest, Char.is_eq(char, '}'), Char.is_eq(char, '{'), char,
        name, {==}, {==}, got, most => was => inner_clean(rest, most, was))

# a name that is kept has a character
law filled_is:
  for part: Declared.Part
  for +name: String
  for +got: {Declared.filled(part) == Declared.Slot{name} : Declared.Part}
  {part == Declared.Slot{name} : Declared.Part}

def filled_is(part, name, got):
  match part:
    case Declared.Slot{SCon{_, _}}:
      got
    case Declared.Slot{SNil{}}:
      Empty.absurd({Declared.Slot{""} == Declared.Slot{name} : Declared.Part},
        not_named(Declared.Bad{}, name, {==}, got))
    case Declared.Lit{}:
      Empty.absurd({Declared.Lit{} == Declared.Slot{name} : Declared.Part},
        not_named(Declared.Bad{}, name, {==}, got))
    case Declared.Bad{}:
      Empty.absurd({Declared.Bad{} == Declared.Slot{name} : Declared.Part},
        not_named(Declared.Bad{}, name, {==}, got))

law filled_full:
  for part: Declared.Part
  for +name: String
  for +got: {Declared.filled(part) == Declared.Slot{name} : Declared.Part}
  {String.is_empty(name) == False{} : Bool}

def filled_full(part, name, got):
  match part:
    case Declared.Slot{SCon{+char, +more}}:
      %Equal.cong(Declared.Part, String, p => name_of(p),
        Declared.Slot{SCon{char, more}}, Declared.Slot{name}, got) :
        {String.is_empty(_) == False{} : Bool}
      {==}
    case Declared.Slot{SNil{}}:
      Empty.absurd({String.is_empty(name) == False{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))
    case Declared.Lit{}:
      Empty.absurd({String.is_empty(name) == False{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))
    case Declared.Bad{}:
      Empty.absurd({String.is_empty(name) == False{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))

law filled_no_text:
  for part: Declared.Part
  {is_text(Declared.filled(part)) == False{} : Bool}

def filled_no_text(part):
  match part:
    case Declared.Slot{SCon{_, _}}:
      {==}
    case Declared.Slot{SNil{}}:
      {==}
    case Declared.Lit{}:
      {==}
    case Declared.Bad{}:
      {==}

# --- a part of a path ---

# what `slots` and `braced` need of a part that is text
law no_brace_first:
  for +part: String
  for +no: {Declared.opens(part, '{') == False{} : Bool}
  {Declared.is_slot(part) == False{} : Bool}

def no_brace_first(part, no):
  match part:
    case SNil{}:
      {==}
    case SCon{+char, +more}:
      %Equal.sym(Bool, Char.is_eq(char, '{'), False{}, no) :
        {Bool.and(String.starts_with.go.if("", more, _),
          String.ends_with(SCon{char, more}, "}")) == False{} : Bool}
      {==}

law text_clean:
  for clean: Bool
  for +got: {Declared.literal(clean) == Declared.Lit{} : Declared.Part}
  {Bool.not(clean) == False{} : Bool}

def text_clean(clean, got):
  match clean:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.absurd(Equal.cong(
        Declared.Part, Bool, p => is_text(p), Declared.Lit{}, Declared.Bad{},
        Equal.sym(Declared.Part, Declared.Bad{}, Declared.Lit{}, got))))

# what a part is that is text, by whether it starts with a `{`
law text_is:
  for brace: Bool
  for +part: String
  for +got: {Declared.classed(brace, part) == Declared.Lit{} : Declared.Part}
  {Bool.or(brace, Bool.not(Declared.clean(part))) == False{} : Bool}

def text_is(brace, part, got):
  match brace part:
    case True{} SCon{_, +rest}:
      Empty.absurd({True{} == False{} : Bool}, Bools.absurd(Equal.trans(Bool,
        True{}, is_text(Declared.filled(Declared.inner(rest,
          Declared.opens(rest, '}'), Declared.opens(rest, '{')))), False{},
        Equal.cong(Declared.Part, Bool, p => is_text(p), Declared.Lit{},
          Declared.filled(Declared.inner(rest, Declared.opens(rest, '}'),
            Declared.opens(rest, '{'))),
          Equal.sym(Declared.Part, Declared.filled(Declared.inner(rest,
            Declared.opens(rest, '}'), Declared.opens(rest, '{'))),
            Declared.Lit{}, got)),
        filled_no_text(Declared.inner(rest, Declared.opens(rest, '}'),
          Declared.opens(rest, '{'))))))
    case True{} SNil{}:
      Empty.absurd({True{} == False{} : Bool}, Bools.absurd(Equal.cong(
        Declared.Part, Bool, p => is_text(p), Declared.Lit{}, Declared.Bad{},
        Equal.sym(Declared.Part, Declared.Bad{}, Declared.Lit{}, got))))
    case False{} +text:
      text_clean(Declared.clean(text), got)

# the part a name makes is one
law name_slot:
  for +name: String
  {Declared.is_slot(SCon{'{', String.append(name, "}")}) == True{} : Bool}

def name_slot(name):
  %Equal.sym(Bool,
    String.ends_with(SCon{'{', String.append(name, "}")}, "}"), True{},
    closes('{', name)) :
    {Bool.and(String.starts_with(SCon{'{', String.append(name, "}")}, "{"), _)
      == True{} : Bool}
  {==}

# a path part that is a name: what `slots` and `braced` say of it
law named_part:
  for +name: String
  for +full: {String.is_empty(name) == False{} : Bool}
  for +clean: {Declared.clean(name) == True{} : Bool}
  {Declared.braced(SCon{'{', String.append(name, "}")}) == True{} : Bool}

def named_part(name, full, clean):
  %Equal.sym(Bool, Declared.is_slot(SCon{'{', String.append(name, "}")}),
    True{}, name_slot(name)) :
    {Bool.pick(Bool, _,
      Bool.and(Bool.not(String.is_empty(Declared.slot(SCon{'{',
        String.append(name, "}")}))),
        Declared.plain(Declared.slot(SCon{'{', String.append(name, "}")}))),
      Declared.plain(SCon{'{', String.append(name, "}")})) == True{} : Bool}
  %Equal.sym(String, Declared.slot(SCon{'{', String.append(name, "}")}), name,
    named('{', name)) :
    {Bool.and(Bool.not(String.is_empty(_)), Declared.plain(_)) == True{}
      : Bool}
  %Equal.sym(Bool, String.is_empty(name), False{}, full) :
    {Bool.and(Bool.not(_), Declared.plain(name)) == True{} : Bool}
  clean_plain(name, clean)

# text that is no name
law no_name:
  for clean: Bool
  {is_name(Declared.literal(clean)) == False{} : Bool}

def no_name(clean):
  match clean:
    case True{}:
      {==}
    case False{}:
      {==}

# that a part that is a name is a `{`, a name and a `}`, by whether it starts
# with a `{`
law slot_shape:
  for brace: Bool
  for +part: String
  for +name: String
  for +opened: {Declared.opens(part, '{') == brace : Bool}
  for +got: {Declared.classed(brace, part) == Declared.Slot{name}
    : Declared.Part}
  {part == SCon{'{', String.append(name, "}")} : String}

def slot_shape(brace, part, name, opened, got):
  match brace part:
    case True{} SCon{+char, +rest}:
      +inside = {Declared.inner(rest, Declared.opens(rest, '}'),
        Declared.opens(rest, '{')) : Declared.Part}
      Equal.trans(String, SCon{char, rest}, SCon{'{', rest},
        SCon{'{', String.append(name, "}")},
        Equal.cong(Char, String, c => SCon{c, rest}, char, '{',
          Text.char_equal(char, '{', opened)),
        Equal.cong(String, String, x => SCon{'{', x}, rest,
          String.append(name, "}"),
          inner_is(rest, name, filled_is(inside, name, got))))
    case True{} SNil{}:
      Empty.absurd({"" == SCon{'{', String.append(name, "}")} : String},
        not_named(Declared.Bad{}, name, {==}, got))
    case False{} +text:
      Empty.absurd({text == SCon{'{', String.append(name, "}")} : String},
        not_named(Declared.literal(Declared.clean(text)), name,
          no_name(Declared.clean(text)), got))

# whose name is one
law slot_full:
  for brace: Bool
  for +part: String
  for +name: String
  for +got: {Declared.classed(brace, part) == Declared.Slot{name}
    : Declared.Part}
  {String.is_empty(name) == False{} : Bool}

def slot_full(brace, part, name, got):
  match brace part:
    case True{} SCon{_, +rest}:
      filled_full(Declared.inner(rest, Declared.opens(rest, '}'),
        Declared.opens(rest, '{')), name, got)
    case True{} SNil{}:
      Empty.absurd({String.is_empty(name) == False{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))
    case False{} +text:
      Empty.absurd({String.is_empty(name) == False{} : Bool},
        not_named(Declared.literal(Declared.clean(text)), name,
          no_name(Declared.clean(text)), got))

# and has no brace
law slot_clean:
  for brace: Bool
  for +part: String
  for +name: String
  for +got: {Declared.classed(brace, part) == Declared.Slot{name}
    : Declared.Part}
  {Declared.clean(name) == True{} : Bool}

def slot_clean(brace, part, name, got):
  match brace part:
    case True{} SCon{_, +rest}:
      inner_clean(rest, name, filled_is(Declared.inner(rest,
        Declared.opens(rest, '}'), Declared.opens(rest, '{')), name, got))
    case True{} SNil{}:
      Empty.absurd({Declared.clean(name) == True{} : Bool},
        not_named(Declared.Bad{}, name, {==}, got))
    case False{} +text:
      Empty.absurd({Declared.clean(name) == True{} : Bool},
        not_named(Declared.literal(Declared.clean(text)), name,
          no_name(Declared.clean(text)), got))

law not_false:
  for bb: Bool
  for +got: {Bool.not(bb) == False{} : Bool}
  {bb == True{} : Bool}

def not_false(bb, got):
  match bb:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, Bools.absurd(got))

# a part that is text starts with no `{`
law lit_first:
  for +part: String
  for +got: {Declared.classify(part) == Declared.Lit{} : Declared.Part}
  {Declared.opens(part, '{') == False{} : Bool}

def lit_first(part, got):
  Bools.neither_left(Declared.opens(part, '{'),
    Bool.not(Declared.clean(part)),
    text_is(Declared.opens(part, '{'), part, got))

# so it is no input's, and its braces are right
law lit_braced:
  for +part: String
  for +got: {Declared.classify(part) == Declared.Lit{} : Declared.Part}
  {Declared.braced(part) == True{} : Bool}

def lit_braced(part, got):
  +clean = not_false(Declared.clean(part), Bools.neither_right(
    Declared.opens(part, '{'), Bool.not(Declared.clean(part)),
    text_is(Declared.opens(part, '{'), part, got)))
  %Equal.sym(Bool, Declared.is_slot(part), False{},
    no_brace_first(part, lit_first(part, got))) :
    {Bool.pick(Bool, _,
      Bool.and(Bool.not(String.is_empty(Declared.slot(part))),
        Declared.plain(Declared.slot(part))), Declared.plain(part)) == True{}
      : Bool}
  clean_plain(part, clean)

# --- a path's parts ---

# what a walk says of the braces
def right_of(walked: Declared.Walked) -> Bool:
  match walked:
    case Declared.Walked{right, _}:
      right

# and the names it found
def names_of(walked: Declared.Walked) -> List<&2, String>:
  match walked:
    case Declared.Walked{_, names}:
      names

# one part more that is right, of parts that are
law braced_step:
  for part_is: Declared.Part
  for walked: Declared.Walked
  for +part: String
  for +more: List<&2, String>
  for +got: {Declared.classify(part) == part_is : Declared.Part}
  for +right: {right_of(Declared.added(part_is, walked)) == True{} : Bool}
  for ih: @e: {right_of(walked) == True{} : Bool} ->
    {Declared.braced.all(more) == True{} : Bool}
  {Bool.and(Declared.braced(part), Declared.braced.all(more)) == True{} : Bool}

def braced_step(part_is, walked, part, more, got, right, ih):
  match part_is walked:
    case Declared.Lit{} Declared.Walked{ok, names}:
      %Equal.sym(Bool, Declared.braced(part), True{}, lit_braced(part, got)) :
        {Bool.and(_, Declared.braced.all(more)) == True{} : Bool}
      ih(right)
    case Declared.Slot{+name} Declared.Walked{ok, names}:
      %Equal.sym(String, part, SCon{'{', String.append(name, "}")},
        slot_shape(Declared.opens(part, '{'), part, name, {==}, got)) :
        {Bool.and(Declared.braced(_), Declared.braced.all(more)) == True{}
          : Bool}
      %Equal.sym(Bool,
        Declared.braced(SCon{'{', String.append(name, "}")}), True{},
        named_part(name, slot_full(Declared.opens(part, '{'), part, name, got),
          slot_clean(Declared.opens(part, '{'), part, name, got))) :
        {Bool.and(_, Declared.braced.all(more)) == True{} : Bool}
      ih(right)
    case Declared.Bad{} Declared.Walked{ok, names}:
      Empty.absurd({Bool.and(Declared.braced(part), Declared.braced.all(more))
        == True{} : Bool}, Bools.impossible(right))

law names_step:
  for part_is: Declared.Part
  for walked: Declared.Walked
  for +part: String
  for +more: List<&2, String>
  for +got: {Declared.classify(part) == part_is : Declared.Part}
  for +right: {right_of(Declared.added(part_is, walked)) == True{} : Bool}
  for ih: @e: {right_of(walked) == True{} : Bool} ->
    {names_of(walked) == Declared.slots(more) : List<&2, String>}
  {names_of(Declared.added(part_is, walked))
    == I.with(String, Declared.is_slot(part), Declared.slot(part),
      Declared.slots(more)) : List<&2, String>}

def names_step(part_is, walked, part, more, got, right, ih):
  match part_is walked:
    case Declared.Lit{} Declared.Walked{ok, +names}:
      %Equal.sym(Bool, Declared.is_slot(part), False{},
        no_brace_first(part, lit_first(part, got))) :
        {names == I.with(String, _, Declared.slot(part), Declared.slots(more))
          : List<&2, String>}
      ih(right)
    case Declared.Slot{+name} Declared.Walked{ok, +names}:
      %Equal.sym(String, part, SCon{'{', String.append(name, "}")},
        slot_shape(Declared.opens(part, '{'), part, name, {==}, got)) :
        {name <> names == I.with(String, Declared.is_slot(_), Declared.slot(_),
          Declared.slots(more)) : List<&2, String>}
      %Equal.sym(Bool,
        Declared.is_slot(SCon{'{', String.append(name, "}")}), True{},
        name_slot(name)) :
        {name <> names == I.with(String, _,
          Declared.slot(SCon{'{', String.append(name, "}")}),
          Declared.slots(more)) : List<&2, String>}
      %Equal.sym(String, Declared.slot(SCon{'{', String.append(name, "}")}),
        name, named('{', name)) :
        {name <> names == _ <> Declared.slots(more) : List<&2, String>}
      %Equal.sym(List<&2, String>, names, Declared.slots(more), ih(right)) :
        {name <> _ == name <> Declared.slots(more) : List<&2, String>}
      {==}
    case Declared.Bad{} Declared.Walked{ok, names}:
      Empty.absurd({names == I.with(String, Declared.is_slot(part),
        Declared.slot(part), Declared.slots(more)) : List<&2, String>},
        Bools.impossible(right))

# a walk that says yes is of parts whose braces are right
law walk_braced:
  for +parts: List<&2, String>
  for +right: {right_of(Declared.walk(parts)) == True{} : Bool}
  {Declared.braced.all(parts) == True{} : Bool}

def walk_braced(parts, right):
  match parts:
    case Nil{}:
      {==}
    case Con{+part, +more}:
      braced_step(Declared.classify(part), Declared.walk(more), part, more,
        {==}, right, e => walk_braced(more, e))

# and it has the names that `slots` finds
law walk_names:
  for +parts: List<&2, String>
  for +right: {right_of(Declared.walk(parts)) == True{} : Bool}
  {names_of(Declared.walk(parts)) == Declared.slots(parts)
    : List<&2, String>}

def walk_names(parts, right):
  match parts:
    case Nil{}:
      {==}
    case Con{+part, +more}:
      names_step(Declared.classify(part), Declared.walk(more), part, more,
        {==}, right, e => walk_names(more, e))

# --- the checks ---

# whether every check of a list holds
def holds_all(checks: List<&2, Sigma<&2, &2, Bool, _ => String>>) -> Bool:
  match checks:
    case Nil{}:
      True{}
    case Con{Tuple{ok, _}, more}:
      Bool.and(ok, holds_all(more))

# then nothing is wrong
law none_of_all:
  for checks: List<&2, Sigma<&2, &2, Bool, _ => String>>
  for +all: {holds_all(checks) == True{} : Bool}
  {Declared.first(checks) == None{} : Maybe<&2, String>}

def none_of_all(checks, all):
  match checks:
    case Nil{}:
      {==}
    case Con{Tuple{True{}, _}, more}:
      none_of_all(more, all)
    case Con{Tuple{False{}, +why}, +more}:
      Empty.absurd({Declared.first((False{}, why) <> more) == None{}
        : Maybe<&2, String>}, Bools.impossible(all))

# what `fine.rest` holds of is what `checks` lists, with the braces and the
# names as the walk says them
law all_hold_of:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +names: List<&2, String>
  for +braces: {Declared.braced.all(String.split(path, '/')) == True{} : Bool}
  for +found: {names == Declared.slots(String.split(path, '/'))
    : List<&2, String>}
  for +rest: {Declared.fine.rest(path, inputs, answer, True{}, names,
    I.names(I.Path{}, inputs), List.append(&2, String,
      Names.names_in(answer), Declared.titles(inputs))) == True{} : Bool}
  {holds_all(Declared.checks(path, inputs, answer)) == True{} : Bool}

def all_hold_of(path, inputs, answer, names, braces, found, rest):
  %Equal.sym(Bool, Declared.braced.all(String.split(path, '/')), True{},
    braces) :
    {Declared.fine.rest(path, inputs, answer, _,
      Declared.slots(String.split(path, '/')), I.names(I.Path{}, inputs),
      List.append(&2, String, Names.names_in(answer), Declared.titles(inputs)))
      == True{} : Bool}
  %found : {Declared.fine.rest(path, inputs, answer, True{}, _,
    I.names(I.Path{}, inputs), List.append(&2, String,
      Names.names_in(answer), Declared.titles(inputs))) == True{} : Bool}
  rest

# a yes is sure, by what the walk of the path says
law sure_at:
  for walked: Declared.Walked
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +walk: {Declared.walk(String.split(path, '/')) == walked
    : Declared.Walked}
  for +yes: {Declared.fine.on(walked, path, inputs, answer) == True{} : Bool}
  {Declared.first(Declared.checks(path, inputs, answer)) == None{}
    : Maybe<&2, String>}

def sure_at(walked, path, inputs, answer, walk, yes):
  match walked:
    case Declared.Walked{+right, +names}:
      +parts = {String.split(path, '/') : List<&2, String>}
      +named = {I.names(I.Path{}, inputs) : List<&2, String>}
      +shapes = {List.append(&2, String, Names.names_in(answer),
        Declared.titles(inputs)) : List<&2, String>}
      +rest = {Declared.fine.rest(path, inputs, answer, True{}, names, named,
        shapes) : Bool}
      +ok = Equal.trans(Bool, right_of(Declared.walk(parts)), right, True{},
        Equal.cong(Declared.Walked, Bool, w => right_of(w),
          Declared.walk(parts), Declared.Walked{right, names}, walk),
        Bools.left(right, rest, yes))
      +found = Equal.trans(List<&2, String>, names,
        names_of(Declared.walk(parts)), Declared.slots(parts),
        Equal.sym(List<&2, String>, names_of(Declared.walk(parts)), names,
          Equal.cong(Declared.Walked, List<&2, String>, w => names_of(w),
            Declared.walk(parts), Declared.Walked{right, names}, walk)),
        walk_names(parts, ok))
      none_of_all(Declared.checks(path, inputs, answer),
        all_hold_of(path, inputs, answer, names, walk_braced(parts, ok), found,
          Bools.right(right, rest, yes)))

# `trouble` is the first thing that is wrong, as `checks` lists them
law trouble_first:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  {Declared.trouble(path, inputs, answer)
    == Declared.first(Declared.checks(path, inputs, answer))
    : Maybe<&2, String>}

law first_at:
  for bb: Bool
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +yes: {Declared.fine(path, inputs, answer) == bb : Bool}
  {Declared.trouble.on(bb, path, inputs, answer)
    == Declared.first(Declared.checks(path, inputs, answer))
    : Maybe<&2, String>}

def first_at(bb, path, inputs, answer, yes):
  match bb:
    case True{}:
      Equal.sym(Maybe<&2, String>,
        Declared.first(Declared.checks(path, inputs, answer)), None{},
        sure_at(Declared.walk(String.split(path, '/')), path, inputs, answer,
          {==}, yes))
    case False{}:
      {==}

def trouble_first(path, inputs, answer):
  first_at(Declared.fine(path, inputs, answer), path, inputs, answer, {==})

# so of a route with nothing wrong, every check of the list holds
law listed:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  {Declared.first(Declared.checks(path, inputs, answer)) == None{}
    : Maybe<&2, String>}

def listed(path, inputs, answer, sound):
  Equal.trans(Maybe<&2, String>,
    Declared.first(Declared.checks(path, inputs, answer)),
    Declared.trouble(path, inputs, answer), None{},
    Equal.sym(Maybe<&2, String>, Declared.trouble(path, inputs, answer),
      Declared.first(Declared.checks(path, inputs, answer)),
      trouble_first(path, inputs, answer)),
    sound)
