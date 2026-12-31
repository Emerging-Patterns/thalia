# that src/route.bend's `matched`, which splits a route's path only when the
# walk along the request's parts can't tell that it is another's, is `slots` of
# the path's parts
import Base
import ezhttp@0.60.0.0/src/qs.bend as Qs
import 0x1e8eeff0ecfeaa56788a575ea7eb0cdc/src/facts/bools.bend as Bools
import 0x1e8eeff0ecfeaa56788a575ea7eb0cdc/src/facts/text.bend as Text
import ../../src/declared.bend as Declared
import ../../src/route.bend as R

# what `slots` says of parts whose first is taken as it is written
def literal(
  route: List<&2, String>,
  got: String,
  more: List<&2, String>
) -> Maybe<&2, List<&2, Qs.Kv()>>:
  match route:
    case Nil{}:
      None{}
    case Con{want, route}:
      R.both(R.given(String.eq(want, got), Nil{}), R.slots(route, more))

# no parts but none are a split path's
law none_left:
  for bb: Bool
  for +char: Char
  for +rest: List<&2, String>
  {R.slots(String.split.fin(char, rest, bb), Nil{}) == None{}
    : Maybe<&2, List<&2, Qs.Kv()>>}

def none_left(bb, char, rest):
  match bb:
    case True{}:
      {==}
    case False{}:
      match rest:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}

law split_left:
  for +path: String
  {R.slots(String.split(path, '/'), Nil{}) == None{}
    : Maybe<&2, List<&2, Qs.Kv()>>}

def split_left(path):
  match path:
    case SNil{}:
      {==}
    case SCon{+char, +rest}:
      none_left(Char.is_eq(char, '/'), char, String.split(rest, '/'))

# whether a path's first character is a `{`
def braces(path: String) -> Bool:
  match path:
    case SNil{}:
      False{}
    case SCon{char, _}:
      Char.is_eq(char, '{')

# the first of the parts of a split path
def head(parts: List<&2, String>) -> String:
  match parts:
    case Nil{}:
      ""
    case Con{part, _}:
      part

# adding a character to the first part starts it with that
law pushed:
  for +char: Char
  for +parts: List<&2, String>
  for plain: {Char.is_eq(char, '{') == False{} : Bool}
  {Declared.is_slot(head(String.split.push(char, parts))) == False{} : Bool}

def pushed(char, parts, plain):
  match parts:
    case Nil{}:
      %Equal.sym(Bool, Char.is_eq(char, '{'), False{}, plain) :
        {Bool.and(String.starts_with.go.if("", "", _),
          String.ends_with(SCon{char, ""}, "}")) == False{} : Bool}
      {==}
    case Con{+first, _}:
      %Equal.sym(Bool, Char.is_eq(char, '{'), False{}, plain) :
        {Bool.and(String.starts_with.go.if("", first, _),
          String.ends_with(SCon{char, first}, "}")) == False{} : Bool}
      {==}

# so the first part of a path that doesn't start with a `{` is no input's
law first_plain:
  for bb: Bool
  for +char: Char
  for +parts: List<&2, String>
  for plain: {Char.is_eq(char, '{') == False{} : Bool}
  {Declared.is_slot(head(String.split.fin(char, parts, bb))) == False{} : Bool}

def first_plain(bb, char, parts, plain):
  match bb:
    case True{}:
      {==}
    case False{}:
      pushed(char, parts, plain)

# with a first part that is no input's, `slots` takes it as it is written
law as_written:
  for +route: List<&2, String>
  for +got: String
  for +more: List<&2, String>
  for plain: {Declared.is_slot(head(route)) == False{} : Bool}
  {R.slots(route, got <> more) == literal(route, got, more)
    : Maybe<&2, List<&2, Qs.Kv()>>}

def as_written(route, got, more, plain):
  match route:
    case Nil{}:
      {==}
    case Con{+want, +rest}:
      %Equal.sym(Bool, Declared.is_slot(want), False{}, plain) :
        {R.both(R.part(_, want, got), R.slots(rest, more))
          == R.both(R.given(String.eq(want, got), Nil{}), R.slots(rest, more))
          : Maybe<&2, List<&2, Qs.Kv()>>}
      {==}

# the walk of a path from its start
def walked(+path: String, left: String, more: List<&2, String>) -> Bool:
  R.near(path, True{}, R.starts(path, '{'), R.starts(path, '/'), left, more)

# what `slots` says of the parts after the first, whatever that one fits
def skipped(
  route: List<&2, String>,
  more: List<&2, String>
) -> Maybe<&2, List<&2, Qs.Kv()>>:
  match route:
    case Nil{}:
      None{}
    case Con{_, route}:
      R.slots(route, more)

# what the walk rules out: the parts from here, or only those after this one
# when it is one that is skipped
def ruled(
  skip: Bool,
  route: List<&2, String>,
  left: String,
  more: List<&2, String>
) -> Maybe<&2, List<&2, Qs.Kv()>>:
  match skip:
    case True{}:
      skipped(route, more)
    case False{}:
      literal(route, left, more)

# nothing with none is none
law none_after:
  for one: Maybe<&2, List<&2, Qs.Kv()>>
  {R.both(one, None{}) == None{} : Maybe<&2, List<&2, Qs.Kv()>>}

def none_after(one):
  match one:
    case None{}:
      {==}
    case Some{_}:
      {==}

# so when the parts after the first are another's, all of them are
law skipped_slots:
  for +route: List<&2, String>
  for +left: String
  for +more: List<&2, String>
  for no: {skipped(route, more) == None{} : Maybe<&2, List<&2, Qs.Kv()>>}
  {R.slots(route, left <> more) == None{} : Maybe<&2, List<&2, Qs.Kv()>>}

def skipped_slots(route, left, more, no):
  match route:
    case Nil{}:
      {==}
    case Con{+want, +rest}:
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>, R.slots(rest, more), None{}, no) :
        {R.both(R.part(Declared.is_slot(want), want, left), _) == None{}
          : Maybe<&2, List<&2, Qs.Kv()>>}
      none_after(R.part(Declared.is_slot(want), want, left))

# the first part of a path that doesn't start with a `{` is no input's
law plain_head:
  for +path: String
  for eb: {R.starts(path, '{') == False{} : Bool}
  {Declared.is_slot(head(String.split(path, '/'))) == False{} : Bool}

def plain_head(path, eb):
  match path:
    case SNil{}:
      {==}
    case SCon{+char, +rest}:
      first_plain(Char.is_eq(char, '/'), char, String.split(rest, '/'), eb)

# so what the walk rules out from a path's start, `slots` rules out
law from_ruled:
  for skip: Bool
  for +path: String
  for +left: String
  for +more: List<&2, String>
  for eb: {R.starts(path, '{') == skip : Bool}
  for no: {ruled(skip, String.split(path, '/'), left, more) == None{}
    : Maybe<&2, List<&2, Qs.Kv()>>}
  {R.slots(String.split(path, '/'), left <> more) == None{}
    : Maybe<&2, List<&2, Qs.Kv()>>}

def from_ruled(skip, path, left, more, eb, no):
  match skip:
    case True{}:
      skipped_slots(String.split(path, '/'), left, more, no)
    case False{}:
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>,
        R.slots(String.split(path, '/'), left <> more),
        literal(String.split(path, '/'), left, more),
        as_written(String.split(path, '/'), left, more, plain_head(path, eb))) :
        {_ == None{} : Maybe<&2, List<&2, Qs.Kv()>>}
      no

# past a `/` the request's next part is taken, when there is one
law after_slash:
  for skip: Bool
  for +char: Char
  for +rest: String
  for +left: String
  for +more: List<&2, String>
  for no: {R.near(SCon{char, rest}, True{}, skip, True{}, left, more)
    == False{} : Bool}
  for deeper: @+part: String -> @+others: List<&2, String> ->
    @+off: {walked(rest, part, others) == False{} : Bool} ->
    {R.slots(String.split(rest, '/'), part <> others) == None{}
      : Maybe<&2, List<&2, Qs.Kv()>>}
  {ruled(skip, "" <> String.split(rest, '/'), left, more) == None{}
    : Maybe<&2, List<&2, Qs.Kv()>>}

def after_slash(skip, char, rest, left, more, no, deeper):
  match skip left more:
    case True{} _ Nil{}:
      split_left(rest)
    case True{} _ Con{+part, +others}:
      deeper(part)(others)(no)
    case False{} SNil{} Nil{}:
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>,
        R.slots(String.split(rest, '/'), Nil{}), None{}, split_left(rest)) :
        {R.both(Some{Nil{}}, _) == None{} : Maybe<&2, List<&2, Qs.Kv()>>}
      {==}
    case False{} SNil{} Con{+part, +others}:
      %Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>,
        R.slots(String.split(rest, '/'), part <> others), None{},
        deeper(part)(others)(no)) :
        {R.both(Some{Nil{}}, _) == None{} : Maybe<&2, List<&2, Qs.Kv()>>}
      {==}
    case False{} SCon{_, _} _:
      {==}

# a character more on the first part, which the request's part doesn't start
# with, or which it does and the rest is another's
law after_char.text:
  for +first: String
  for +others: List<&2, String>
  for bb: Bool
  for +rest: String
  for +left: String
  for +more: List<&2, String>
  for no: {R.near(rest, bb, False{}, R.starts(rest, '/'), left, more)
    == False{} : Bool}
  for ih: @e: {R.near(rest, True{}, False{}, R.starts(rest, '/'), left, more)
    == False{} : Bool} ->
    {R.both(R.given(String.eq(first, left), Nil{}), R.slots(others, more))
      == None{} : Maybe<&2, List<&2, Qs.Kv()>>}
  {R.both(R.given(String.eq.go(first, left, bb), Nil{}),
    R.slots(others, more)) == None{} : Maybe<&2, List<&2, Qs.Kv()>>}

def after_char.text(first, others, bb, rest, left, more, no, ih):
  match bb:
    case False{}:
      {==}
    case True{}:
      ih(no)

# a split path has a part at least
def some(parts: List<&2, String>) -> Bool:
  match parts:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

law some_split.fin:
  for bb: Bool
  for +char: Char
  for +parts: List<&2, String>
  {some(String.split.fin(char, parts, bb)) == True{} : Bool}

def some_split.fin(bb, char, parts):
  match bb:
    case True{}:
      {==}
    case False{}:
      match parts:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}

law some_split:
  for +path: String
  {some(String.split(path, '/')) == True{} : Bool}

def some_split(path):
  match path:
    case SNil{}:
      {==}
    case SCon{+char, +rest}:
      some_split.fin(Char.is_eq(char, '/'), char, String.split(rest, '/'))

# what comes after any other character of a path the walk refused
law after_char:
  for skip: Bool
  for +char: Char
  for +rest: String
  for +parts: List<&2, String>
  for +left: String
  for +more: List<&2, String>
  for has: {some(parts) == True{} : Bool}
  for no: {R.near(SCon{char, rest}, True{}, skip, False{}, left, more)
    == False{} : Bool}
  for ih: @+on: Bool -> @+part: String ->
    @e: {R.near(rest, True{}, on, R.starts(rest, '/'), part, more)
      == False{} : Bool} ->
    {ruled(on, parts, part, more) == None{} : Maybe<&2, List<&2, Qs.Kv()>>}
  {ruled(skip, String.split.push(char, parts), left, more) == None{}
    : Maybe<&2, List<&2, Qs.Kv()>>}

def after_char(skip, char, rest, parts, left, more, has, no, ih):
  match skip parts left:
    case _ Nil{} _:
      Empty.absurd({ruled(skip, String.split.push(char, Nil{}), left, more)
        == None{} : Maybe<&2, List<&2, Qs.Kv()>>}, Bools.impossible(has))
    case True{} Con{_, _} _:
      ih(True{})(left)(no)
    case False{} Con{_, _} SNil{}:
      {==}
    case False{} Con{+first, +others} SCon{+got, +tail}:
      after_char.text(first, others, Char.is_eq(char, got), rest, tail, more,
        no, ih(False{})(tail))

# what comes after a first character, by whether it is a `/`, of a path the
# walk refused
law after:
  for slash: Bool
  for +skip: Bool
  for +char: Char
  for es: {Char.is_eq(char, '/') == slash : Bool}
  for +rest: String
  for +left: String
  for +more: List<&2, String>
  for no: {R.near(SCon{char, rest}, True{}, skip, slash, left, more)
    == False{} : Bool}
  for deeper: @+part: String -> @+others: List<&2, String> ->
    @+off: {walked(rest, part, others) == False{} : Bool} ->
    {R.slots(String.split(rest, '/'), part <> others) == None{}
      : Maybe<&2, List<&2, Qs.Kv()>>}
  for ih: @+on: Bool -> @+part: String ->
    @e: {R.near(rest, True{}, on, R.starts(rest, '/'), part, more)
      == False{} : Bool} ->
    {ruled(on, String.split(rest, '/'), part, more) == None{}
      : Maybe<&2, List<&2, Qs.Kv()>>}
  {ruled(skip, String.split(SCon{char, rest}, '/'), left, more) == None{}
    : Maybe<&2, List<&2, Qs.Kv()>>}

def after(slash, skip, char, es, rest, left, more, no, deeper, ih):
  match slash:
    case True{}:
      %Equal.sym(Bool, Char.is_eq(char, '/'), True{}, es) :
        {ruled(skip, String.split.fin(char, String.split(rest, '/'), _), left,
          more) == None{} : Maybe<&2, List<&2, Qs.Kv()>>}
      after_slash(skip, char, rest, left, more, no, deeper)
    case False{}:
      %Equal.sym(Bool, Char.is_eq(char, '/'), False{}, es) :
        {ruled(skip, String.split.fin(char, String.split(rest, '/'), _), left,
          more) == None{} : Maybe<&2, List<&2, Qs.Kv()>>}
      after_char(skip, char, rest, String.split(rest, '/'), left, more,
        some_split(rest), no, ih)

# the walk refused a path: what it rules out, `slots` rules out
law refused:
  for +path: String
  for +skip: Bool
  for +left: String
  for +more: List<&2, String>
  for no: {R.near(path, True{}, skip, R.starts(path, '/'), left, more)
    == False{} : Bool}
  {ruled(skip, String.split(path, '/'), left, more) == None{}
    : Maybe<&2, List<&2, Qs.Kv()>>}

def refused(path, skip, left, more, no):
  match path:
    case SNil{}:
      match skip left more:
        case True{} _ Nil{}:
          Empty.absurd({ruled(True{}, String.split("", '/'), left, Nil{})
            == None{} : Maybe<&2, List<&2, Qs.Kv()>>}, Bools.absurd(no))
        case True{} _ Con{_, _}:
          {==}
        case False{} SNil{} Nil{}:
          Empty.absurd({ruled(False{}, String.split("", '/'), "", Nil{})
            == None{} : Maybe<&2, List<&2, Qs.Kv()>>}, Bools.absurd(no))
        case False{} SNil{} Con{_, _}:
          {==}
        case False{} SCon{_, _} _:
          {==}
    case SCon{+char, +rest}:
      after(Char.is_eq(char, '/'), skip, char, {==}, rest, left, more, no,
        part => others => +off => from_ruled(R.starts(rest, '{'), rest, part,
          others, {==}, refused(rest, R.starts(rest, '{'), part, others, off)),
        on => part => off => refused(rest, on, part, more, off))

# `matched`, by what the walk says
law matched_at:
  for bb: Bool
  for +path: String
  for +part: String
  for +more: List<&2, String>
  for +eb: {walked(path, part, more) == bb : Bool}
  {R.matched.on(bb, path, part <> more)
    == R.slots(String.split(path, '/'), part <> more)
    : Maybe<&2, List<&2, Qs.Kv()>>}

def matched_at(bb, path, part, more, eb):
  match bb:
    case True{}:
      {==}
    case False{}:
      Equal.sym(Maybe<&2, List<&2, Qs.Kv()>>,
        R.slots(String.split(path, '/'), part <> more), None{},
        from_ruled(R.starts(path, '{'), path, part, more, {==},
          refused(path, R.starts(path, '{'), part, more, eb)))

# `matched` is `slots` of a path's parts
law matched_slots:
  for +path: String
  for +parts: List<&2, String>
  {R.matched(path, parts) == R.slots(String.split(path, '/'), parts)
    : Maybe<&2, List<&2, Qs.Kv()>>}

def matched_slots(path, parts):
  match parts:
    case Nil{}:
      {==}
    case Con{+part, +more}:
      matched_at(walked(path, part, more), path, part, more, {==})
