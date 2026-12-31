# What is read quickly is what is read.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./defs/values.bend as Values
import ../check.bend as Check
import ../number.bend as N
import ../quick.bend as Quick
import ../dict.bend as Dict
import ./defs/reads.bend as Defs
import ../shape.bend as S
import ../declared.bend as Declared
import ./bools.bend as Bools
import ./leaves.bend as Leaves
import ./reads.bend as Reads
import ./map.bend as Map
import ./round_trip.bend as RoundTrip
import ./turns.bend as Turns
import ../form.bend as Form

# --- what was read, taken apart ---

# there is not nothing
law not_none:
  for -A: Data
  for +value: A
  for +hh: {None{} == Some{value} : Maybe<&2, A>}
  Empty

# by whether there is something
def not_none(A, value, hh):
  Bools.impossible(Equal.cong(Maybe<&2, A>, Bool, xx => Maybe.is_some(&2, A, xx),
    None{}, Some{value}, hh))

# the same something is of the same
law some_same:
  for -A: Data
  for +one: A
  for +two: A
  for +hh: {Some{one} == Some{two} : Maybe<&2, A>}
  {one == two : A}

# by what it is of
def some_same(A, one, two, hh):
  Equal.cong(Maybe<&2, A>, A, xx => Maybe.default(&2, A, xx, one), Some{one},
    Some{two}, hh)

# what was read when it was so, was so
law when_so:
  for -A: Data
  for +holds: Bool
  for +got: Maybe<&2, A>
  for +value: A
  for +hh: {Quick.when(A, holds, got) == Some{value} : Maybe<&2, A>}
  {holds == True{} : Bool}

# by the cases of holds
def when_so(A, holds, got, value, hh):
  match holds:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, not_none(A, value, hh))

# and was read
law when_got:
  for -A: Data
  for +holds: Bool
  for +got: Maybe<&2, A>
  for +value: A
  for +hh: {Quick.when(A, holds, got) == Some{value} : Maybe<&2, A>}
  {got == Some{value} : Maybe<&2, A>}

# by the cases of holds
def when_got(A, holds, got, value, hh):
  match holds:
    case True{}:
      hh
    case False{}:
      Empty.absurd({got == Some{value} : Maybe<&2, A>}, not_none(A, value, hh))

# the first of a list there may be, else this
def head_of(-A: Data, got: Maybe<&2, List<&2, A>>, other: A) -> A:  # noqa: L001 only proofs read it
  match got:
    case Some{Con{one, _}}:
      one
    case _:
      other

# those after it
def tail_of(-A: Data, got: Maybe<&2, List<&2, A>>) -> List<&2, A>:  # noqa: L001 only proofs read it
  match got:
    case Some{Con{_, more}}:
      more
    case _:
      Nil{}

# whether there is one
def has_one(-A: Data, got: Maybe<&2, List<&2, A>>) -> Bool:  # noqa: L001 only proofs read it
  match got:
    case Some{Con{_, _}}:
      True{}
    case _:
      False{}

# a value was read when it was with others
law cons_one:
  for -A: Data
  for +one: Maybe<&2, A>
  for +more: Maybe<&2, List<&2, A>>
  for +value: A
  for +values: List<&2, A>
  for +hh: {Quick.cons(A, one, more) == Some{value <> values}
    : Maybe<&2, List<&2, A>>}
  {one == Some{value} : Maybe<&2, A>}

# by the cases of one and more
def cons_one(A, one, more, value, values, hh):
  match one more:
    case Some{+xx} Some{+xs}:
      Equal.cong(Maybe<&2, List<&2, A>>, Maybe<&2, A>,
        zz => Some{head_of(A, zz, xx)}, Some{xx <> xs}, Some{value <> values},
        hh)
    case None{} _:
      Empty.absurd({None{} == Some{value} : Maybe<&2, A>},
        not_none(List<&2, A>, value <> values, hh))
    case Some{+xx} None{}:
      Empty.absurd({Some{xx} == Some{value} : Maybe<&2, A>},
        not_none(List<&2, A>, value <> values, hh))

# and so were the others
law cons_more:
  for -A: Data
  for +one: Maybe<&2, A>
  for +more: Maybe<&2, List<&2, A>>
  for +value: A
  for +values: List<&2, A>
  for +hh: {Quick.cons(A, one, more) == Some{value <> values}
    : Maybe<&2, List<&2, A>>}
  {more == Some{values} : Maybe<&2, List<&2, A>>}

# by the cases of one and more
def cons_more(A, one, more, value, values, hh):
  match one more:
    case Some{+xx} Some{+xs}:
      Equal.cong(Maybe<&2, List<&2, A>>, Maybe<&2, List<&2, A>>,
        zz => Some{tail_of(A, zz)}, Some{xx <> xs}, Some{value <> values}, hh)
    case None{} +more:
      Empty.absurd({more == Some{values} : Maybe<&2, List<&2, A>>},
        not_none(List<&2, A>, value <> values, hh))
    case Some{_} None{}:
      Empty.absurd({None{} == Some{values} : Maybe<&2, List<&2, A>>},
        not_none(List<&2, A>, value <> values, hh))

# and they are not none
law cons_some:
  for -A: Data
  for +one: Maybe<&2, A>
  for +more: Maybe<&2, List<&2, A>>
  for +hh: {Quick.cons(A, one, more) == Some{Nil{}} : Maybe<&2, List<&2, A>>}
  Empty

# by the cases of one and more
def cons_some(A, one, more, hh):
  match one more:
    case Some{+xx} Some{+xs}:
      Bools.absurd(Equal.cong(Maybe<&2, List<&2, A>>, Bool, zz => has_one(A, zz),
        Some{xx <> xs}, Some{Nil{}}, hh))
    case None{} _:
      not_none(List<&2, A>, Nil{}, hh)
    case Some{_} None{}:
      not_none(List<&2, A>, Nil{}, hh)

# the first of two there may be, else this
def left_of(  # noqa: L001 only proofs read it
  -A: Data,
  -B: Data,
  got: Maybe<&2, Sigma<&2, &2, A, _ => B>>,
  other: A
) -> A:
  match got:
    case Some{(one, _)}:
      one
    case None{}:
      other

# the second
def right_of(  # noqa: L001 only proofs read it
  -A: Data,
  -B: Data,
  got: Maybe<&2, Sigma<&2, &2, A, _ => B>>,
  other: B
) -> B:
  match got:
    case Some{(_, two)}:
      two
    case None{}:
      other

# the first of two was read when both were
law both_one:
  for -A: Data
  for -B: Data
  for +one: Maybe<&2, A>
  for +two: Maybe<&2, B>
  for +xx: A
  for +yy: B
  for +hh: {Quick.both(A, B, one, two) == Some{(xx, yy)}
    : Maybe<&2, Sigma<&2, &2, A, _ => B>>}
  {one == Some{xx} : Maybe<&2, A>}

# by the cases of one and two
def both_one(A, B, one, two, xx, yy, hh):
  match one two:
    case Some{+aa} Some{+bb}:
      Equal.cong(Maybe<&2, Sigma<&2, &2, A, _ => B>>, Maybe<&2, A>,
        zz => Some{left_of(A, B, zz, aa)}, Some{(aa, bb)}, Some{(xx, yy)}, hh)
    case None{} _:
      Empty.absurd({None{} == Some{xx} : Maybe<&2, A>},
        not_none(Sigma<&2, &2, A, _ => B>, (xx, yy), hh))
    case Some{+aa} None{}:
      Empty.absurd({Some{aa} == Some{xx} : Maybe<&2, A>},
        not_none(Sigma<&2, &2, A, _ => B>, (xx, yy), hh))

# and so was the second
law both_two:
  for -A: Data
  for -B: Data
  for +one: Maybe<&2, A>
  for +two: Maybe<&2, B>
  for +xx: A
  for +yy: B
  for +hh: {Quick.both(A, B, one, two) == Some{(xx, yy)}
    : Maybe<&2, Sigma<&2, &2, A, _ => B>>}
  {two == Some{yy} : Maybe<&2, B>}

# by the cases of one and two
def both_two(A, B, one, two, xx, yy, hh):
  match one two:
    case Some{+aa} Some{+bb}:
      Equal.cong(Maybe<&2, Sigma<&2, &2, A, _ => B>>, Maybe<&2, B>,
        zz => Some{right_of(A, B, zz, bb)}, Some{(aa, bb)}, Some{(xx, yy)}, hh)
    case None{} +two:
      Empty.absurd({two == Some{yy} : Maybe<&2, B>},
        not_none(Sigma<&2, &2, A, _ => B>, (xx, yy), hh))
    case Some{_} None{}:
      Empty.absurd({None{} == Some{yy} : Maybe<&2, B>},
        not_none(Sigma<&2, &2, A, _ => B>, (xx, yy), hh))

# the one value was the only one
law first_back:
  for -A: Data
  for +got: Maybe<&2, List<&2, A>>
  for +value: A
  for +hh: {Quick.first(A, got) == Some{value} : Maybe<&2, A>}
  {got == Some{[value]} : Maybe<&2, List<&2, A>>}

# by the cases of got
def first_back(A, got, value, hh):
  match got:
    case None{}:
      Empty.absurd({None{} == Some{[value]} : Maybe<&2, List<&2, A>>},
        not_none(A, value, hh))
    case Some{Nil{}}:
      Empty.absurd({Some{Nil{}} == Some{[value]} : Maybe<&2, List<&2, A>>},
        not_none(A, value, hh))
    case Some{Con{+one, Nil{}}}:
      Equal.cong(A, Maybe<&2, List<&2, A>>, zz => Some{[zz]}, one, value,
        some_same(A, one, value, hh))
    case Some{Con{+one, Con{+two, +more}}}:
      Empty.absurd({Some{one <> two <> more} == Some{[value]}
        : Maybe<&2, List<&2, A>>}, not_none(A, value, hh))

# a value there may be was the only one, or there was none
law perhaps_back:
  for -A: Data
  for +got: Maybe<&2, List<&2, A>>
  for +value: Maybe<&2, A>
  for +hh: {Quick.perhaps(A, got) == Some{value} : Maybe<&2, Maybe<&2, A>>}
  {got == Some{S.some(A, value)} : Maybe<&2, List<&2, A>>}

# by the cases of got
def perhaps_back(A, got, value, hh):
  match got:
    case None{}:
      Empty.absurd({None{} == Some{S.some(A, value)} : Maybe<&2, List<&2, A>>},
        not_none(Maybe<&2, A>, value, hh))
    case Some{Nil{}}:
      Equal.cong(Maybe<&2, A>, Maybe<&2, List<&2, A>>, zz => Some{S.some(A, zz)},
        None{}, value, some_same(Maybe<&2, A>, None{}, value, hh))
    case Some{Con{+one, Nil{}}}:
      Equal.cong(Maybe<&2, A>, Maybe<&2, List<&2, A>>, zz => Some{S.some(A, zz)},
        Some{one}, value, some_same(Maybe<&2, A>, Some{one}, value, hh))
    case Some{Con{+one, Con{+two, +more}}}:
      Empty.absurd({Some{one <> two <> more} == Some{S.some(A, value)}
        : Maybe<&2, List<&2, A>>}, not_none(Maybe<&2, A>, value, hh))

# a field's value was what there was to read
law held_back:
  for +presence: S.Presence
  for -A: Data
  for +got: Maybe<&2, List<&2, A>>
  for +value: S.Held(presence, A)
  for +hh: {Quick.held(presence, A, got) == Some{value}
    : Maybe<&2, S.Held(presence, A)>}
  {got == Some{S.held(presence, A, value)} : Maybe<&2, List<&2, A>>}

# by the cases of presence
def held_back(presence, A, got, value, hh):
  match presence:
    case S.Optional{}:
      perhaps_back(A, got, value, hh)
    case S.Needed{}:
      first_back(A, got, value, hh)
    case S.Or{_}:
      first_back(A, got, value, hh)
    case S.Omittable{}:
      perhaps_back(A, got, value, hh)

# --- single values ---

# a text
law text_reads:
  for +json: Value.Json
  for +way: List<&2, Value.Json>
  for +value: String
  for +hh: {Json.as_str(json) == Some{value} : Maybe<&2, String>}
  {Check.text(Check.At{way, json}) == Check.Good{value} : Check.Read<String>}

# by rewriting one side into the other
def text_reads(json, way, value, hh):
  Equal.cong(Maybe<&2, String>, Check.Read<String>,
    xx => Check.text.of(xx, Check.At{way, json}), Json.as_str(json),
    Some{value}, hh)

# a name, once it is known what text there is
law one_reads.of:
  for +names: List<&2, String>
  for +txt: Maybe<&2, String>
  for +at: Check.At
  for +value: String
  for +hh: {Quick.one(names, txt) == Some{value} : Maybe<&2, String>}
  {Check.one.on(names, txt, at) == Check.Good{value} : Check.Read<String>}

def one_reads.of(names, txt, at, value, hh):
  match txt:
    case None{}:
      Empty.absurd({Check.one.on(names, None{}, at) == Check.Good{value}
        : Check.Read<String>}, not_none(String, value, hh))
    case Some{+txt}:
      +there = {List.contains(~String, ~String.eq, names, txt) : Bool}
      %Equal.sym(Bool, there, True{},
        when_so(String, there, Some{txt}, value, hh)) : {Check.unless(String, Bool.not(_),
          _u => Check.none.of(Check.listed(names), at), Check.Good{txt})
          == Check.Good{value} : Check.Read<String>}
      Equal.cong(String, Check.Read<String>, xx => Check.Good{xx}, txt, value,
        some_same(String, txt, value,
          when_got(String, there, Some{txt}, value, hh)))

# a text of a form, once it is known what text there is
def formed_reads.of(
  +form: Form.Form,
  txt: Maybe<&2, String>,
  +at: Check.At,
  +value: String,
  +hh: {Quick.formed(form, txt) == Some{value} : Maybe<&2, String>}
) -> {Check.formed.on(form, txt, at) == Check.Good{value} : Check.Read<String>}:
  match txt:
    case None{}:
      Empty.absurd({Check.formed.on(form, None{}, at) == Check.Good{value} : Check.Read<String>},
        not_none(String, value, hh))
    case Some{+txt}:
      +same = {some_same(String, txt, value, when_got(String, Form.holds(form, txt), Some{txt}, value, hh))
        : {txt == value : String}}
      %same : {Check.formed.text(form, txt, at) == Check.Good{_} : Check.Read<String>}
      Leaves.formed_good(form, txt, at, when_so(String, Form.holds(form, txt), Some{txt}, value, hh))

# a number that is counted is
law counted:
  for +raw: String
  for +txt: Maybe<&2, String>
  for +at: Check.At
  for +value: N.Int
  for +hh: {N.count(raw) == N.Is{value} : N.Count}
  {Check.count.on(Some{raw}, txt, at) == Check.Good{N.Is{value}}
    : Check.Read<N.Count>}

# by rewriting one side into the other
def counted(raw, txt, at, value, hh):
  %Equal.sym(N.Count, N.count(raw), N.Is{value}, hh) :
    {Check.count.told(Check.count.num(_, raw), _u => Check.fraction(at))
      == Check.Good{N.Is{value}} : Check.Read<N.Count>}
  {==}

# a whole number from 0 up is what was counted, and within its bounds
law whole_reads.of:
  for +low: U32
  for +high: Maybe<&2, U32>
  for +count: N.Count
  for +raw: String
  for +way: List<&2, Value.Json>
  for +value: U32
  for +same: {N.count(raw) == count : N.Count}
  for +hh: {Quick.whole.of(low, high, count) == Some{value} : Maybe<&2, U32>}
  {Check.whole(low, high, Check.At{way, Value.JNum{raw}}) == Check.Good{value}
    : Check.Read<U32>}

def whole_reads.of(low, high, count, raw, way, value, same, hh):
  match count:
    case N.Is{N.Plus{+size}}:
      +fits = {Bool.and(Bool.not(U32.is_lt(size, low)), Values.under(size, high))
        : Bool}
      +at = {Check.At{way, Value.JNum{raw}} : Check.At}
      %some_same(U32, size, value, when_got(U32, fits, Some{size}, value, hh)) :
        {Check.whole(low, high, at) == Check.Good{_} : Check.Read<U32>}
      Leaves.whole_counted(low, high, size, at,
        counted(raw, None{}, at, N.Plus{size}, same),
        when_so(U32, fits, Some{size}, value, hh))
    case N.Is{N.Minus{_}}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JNum{raw}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))
    case N.Far{_}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JNum{raw}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))
    case N.Odd{}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JNum{raw}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))

# so is one below 0 too
law signed_reads.of:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  for +count: N.Count
  for +raw: String
  for +way: List<&2, Value.Json>
  for +value: N.Int
  for +same: {N.count(raw) == count : N.Count}
  for +hh: {Quick.signed.of(low, high, count) == Some{value} : Maybe<&2, N.Int>}
  {Check.signed(low, high, Check.At{way, Value.JNum{raw}}) == Check.Good{value}
    : Check.Read<N.Int>}

def signed_reads.of(low, high, count, raw, way, value, same, hh):
  match count:
    case N.Is{+size}:
      +fits = {Bool.and(Values.int.over(size, low), Values.int.under(size, high))
        : Bool}
      +at = {Check.At{way, Value.JNum{raw}} : Check.At}
      %some_same(N.Int, size, value,
        when_got(N.Int, fits, Some{size}, value, hh)) :
        {Check.signed(low, high, at) == Check.Good{_} : Check.Read<N.Int>}
      Leaves.signed_counted(low, high, size, at,
        counted(raw, None{}, at, size, same),
        when_so(N.Int, fits, Some{size}, value, hh))
    case N.Far{_}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JNum{raw}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))
    case N.Odd{}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JNum{raw}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))

# a number by its digits, once it is known what they are
law decimal_reads.of:
  for +digits: Maybe<&2, String>
  for +txt: Maybe<&2, String>
  for +at: Check.At
  for +value: S.Decimal
  for +hh: {Quick.decimal.of(digits) == Some{value} : Maybe<&2, S.Decimal>}
  {Check.decimal.on(digits, txt, at) == Check.Good{value}
    : Check.Read<S.Decimal>}

def decimal_reads.of(digits, txt, at, value, hh):
  match digits:
    case None{}:
      Empty.absurd({Check.decimal.on(None{}, txt, at) == Check.Good{value}
        : Check.Read<S.Decimal>}, not_none(S.Decimal, value, hh))
    case Some{+digits}:
      Equal.cong(S.Decimal, Check.Read<S.Decimal>, xx => Check.Good{xx},
        S.Decimal{digits}, value,
        some_same(S.Decimal, S.Decimal{digits}, value, hh))

# a whole number from 0 up
law whole_reads:
  for +low: U32
  for +high: Maybe<&2, U32>
  for +json: Value.Json
  for +way: List<&2, Value.Json>
  for +value: U32
  for +hh: {Quick.whole(low, high, Json.as_num(json)) == Some{value} : Maybe<&2, U32>}
  {Check.whole(low, high, Check.At{way, json}) == Check.Good{value}
    : Check.Read<U32>}

# by the cases of json
def whole_reads(low, high, json, way, value, hh):
  match json:
    case Value.JNum{+raw}:
      whole_reads.of(low, high, N.count(raw), raw, way, value, {==}, hh)
    case Value.JNull{}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JNull{}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))
    case Value.JBool{+aa}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JBool{aa}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))
    case Value.JStr{+aa}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JStr{aa}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))
    case Value.JArr{+aa}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JArr{aa}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))
    case Value.JObj{+aa}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JObj{aa}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))
    case Value.JNil{}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JNil{}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))
    case Value.JCons{+aa, +bb}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JCons{aa, bb}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))
    case Value.JPair{+aa, +bb, +cc}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JPair{aa, bb, cc}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))
    case Value.JSpan{+aa, +bb}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JSpan{aa, bb}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))
    case Value.JBind{+aa, +bb, +cc, +dd}:
      Empty.absurd({Check.whole(low, high, Check.At{way, Value.JBind{aa, bb, cc, dd}})
        == Check.Good{value} : Check.Read<U32>}, not_none(U32, value, hh))

# a whole number
law signed_reads:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  for +json: Value.Json
  for +way: List<&2, Value.Json>
  for +value: N.Int
  for +hh: {Quick.signed(low, high, Json.as_num(json)) == Some{value} : Maybe<&2, N.Int>}
  {Check.signed(low, high, Check.At{way, json}) == Check.Good{value}
    : Check.Read<N.Int>}

# by the cases of json
def signed_reads(low, high, json, way, value, hh):
  match json:
    case Value.JNum{+raw}:
      signed_reads.of(low, high, N.count(raw), raw, way, value, {==}, hh)
    case Value.JNull{}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JNull{}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))
    case Value.JBool{+aa}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JBool{aa}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))
    case Value.JStr{+aa}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JStr{aa}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))
    case Value.JArr{+aa}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JArr{aa}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))
    case Value.JObj{+aa}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JObj{aa}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))
    case Value.JNil{}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JNil{}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))
    case Value.JCons{+aa, +bb}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JCons{aa, bb}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))
    case Value.JPair{+aa, +bb, +cc}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JPair{aa, bb, cc}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))
    case Value.JSpan{+aa, +bb}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JSpan{aa, bb}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))
    case Value.JBind{+aa, +bb, +cc, +dd}:
      Empty.absurd({Check.signed(low, high, Check.At{way, Value.JBind{aa, bb, cc, dd}})
        == Check.Good{value} : Check.Read<N.Int>}, not_none(N.Int, value, hh))

# a number by its digits
law decimal_reads:
  for +json: Value.Json
  for +way: List<&2, Value.Json>
  for +value: S.Decimal
  for +hh: {Quick.decimal(Json.as_num(json)) == Some{value} : Maybe<&2, S.Decimal>}
  {Check.decimal(Check.At{way, json}) == Check.Good{value}
    : Check.Read<S.Decimal>}

# by the cases of json
def decimal_reads(json, way, value, hh):
  match json:
    case Value.JNum{+raw}:
      decimal_reads.of(Json.as_num(Json.num(raw)), None{},
        Check.At{way, Value.JNum{raw}}, value, hh)
    case Value.JNull{}:
      Empty.absurd({Check.decimal(Check.At{way, Value.JNull{}})
        == Check.Good{value} : Check.Read<S.Decimal>}, not_none(S.Decimal, value, hh))
    case Value.JBool{+aa}:
      Empty.absurd({Check.decimal(Check.At{way, Value.JBool{aa}})
        == Check.Good{value} : Check.Read<S.Decimal>}, not_none(S.Decimal, value, hh))
    case Value.JStr{+aa}:
      Empty.absurd({Check.decimal(Check.At{way, Value.JStr{aa}})
        == Check.Good{value} : Check.Read<S.Decimal>}, not_none(S.Decimal, value, hh))
    case Value.JArr{+aa}:
      Empty.absurd({Check.decimal(Check.At{way, Value.JArr{aa}})
        == Check.Good{value} : Check.Read<S.Decimal>}, not_none(S.Decimal, value, hh))
    case Value.JObj{+aa}:
      Empty.absurd({Check.decimal(Check.At{way, Value.JObj{aa}})
        == Check.Good{value} : Check.Read<S.Decimal>}, not_none(S.Decimal, value, hh))
    case Value.JNil{}:
      Empty.absurd({Check.decimal(Check.At{way, Value.JNil{}})
        == Check.Good{value} : Check.Read<S.Decimal>}, not_none(S.Decimal, value, hh))
    case Value.JCons{+aa, +bb}:
      Empty.absurd({Check.decimal(Check.At{way, Value.JCons{aa, bb}})
        == Check.Good{value} : Check.Read<S.Decimal>}, not_none(S.Decimal, value, hh))
    case Value.JPair{+aa, +bb, +cc}:
      Empty.absurd({Check.decimal(Check.At{way, Value.JPair{aa, bb, cc}})
        == Check.Good{value} : Check.Read<S.Decimal>}, not_none(S.Decimal, value, hh))
    case Value.JSpan{+aa, +bb}:
      Empty.absurd({Check.decimal(Check.At{way, Value.JSpan{aa, bb}})
        == Check.Good{value} : Check.Read<S.Decimal>}, not_none(S.Decimal, value, hh))
    case Value.JBind{+aa, +bb, +cc, +dd}:
      Empty.absurd({Check.decimal(Check.At{way, Value.JBind{aa, bb, cc, dd}})
        == Check.Good{value} : Check.Read<S.Decimal>}, not_none(S.Decimal, value, hh))

# true or false
law flag_reads:
  for +json: Value.Json
  for +way: List<&2, Value.Json>
  for +value: Bool
  for +hh: {Json.as_bool(json) == Some{value} : Maybe<&2, Bool>}
  {Check.flag(Check.At{way, json}) == Check.Good{value} : Check.Read<Bool>}

# by rewriting one side into the other
def flag_reads(json, way, value, hh):
  %Equal.sym(Maybe<&2, Bool>, Json.as_bool(json), Some{value}, hh) :
    {Check.flag.on(_, Json.as_str(json), Check.At{way, json})
      == Check.Good{value} : Check.Read<Bool>}
  {==}

# an object
law object_reads:
  for +json: Value.Json
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +hh: {Quick.when(Value.Json, Json.is_obj(json), Some{json}) == Some{value}
    : Maybe<&2, Value.Json>}
  {Check.object(Check.At{way, json}) == Check.Good{value}
    : Check.Read<Value.Json>}

# from Leaves.object_good
def object_reads(json, way, value, hh):
  %some_same(Value.Json, json, value,
    when_got(Value.Json, Json.is_obj(json), Some{json}, value, hh)) :
    {Check.object(Check.At{way, json}) == Check.Good{_}
      : Check.Read<Value.Json>}
  Leaves.object_good(json, way,
    when_so(Value.Json, Json.is_obj(json), Some{json}, value, hh))

# --- values ---

# of nothing nothing is read
law none_read:
  for +shape: S.Shape
  {Quick.read(shape, Nil{}) == Some{Nil{}}
    : Maybe<&2, List<&2, S.Of(shape)>>}

# by the cases of shape
def none_read(shape):
  match shape:
    case S.Str{}:
      {==}
    case S.One{_}:
      {==}
    case S.Formed{_}:
      {==}
    case S.Whole{_, _}:
      {==}
    case S.Signed{_, _}:
      {==}
    case S.Dec{}:
      {==}
    case S.Flag{}:
      {==}
    case S.Obj{}:
      {==}
    case S.Any{}:
      {==}
    case S.Many{_}:
      {==}
    case S.Opt{_}:
      {==}
    case S.Named{_, _}:
      {==}
    case S.Strict{_}:
      {==}
    case S.Dict{_}:
      {==}
    case S.End{}:
      {==}
    case S.Row{_, _, _, _, _}:
      {==}

# of something nothing isn't
law some_read:
  for +shape: S.Shape
  for +json: Value.Json
  for +more: List<&2, Value.Json>
  for +hh: {Quick.read(shape, json <> more) == Some{Nil{}}
    : Maybe<&2, List<&2, S.Of(shape)>>}
  Empty

# by the cases of shape, with cons_some
def some_read(shape, json, more, hh):
  match shape:
    case S.Str{}:
      cons_some(String, Json.as_str(json),
        Quick.read(S.Str{}, more), hh)
    case S.One{+names}:
      cons_some(String, Quick.one(names, Json.as_str(json)),
        Quick.read(S.One{names}, more), hh)
    case S.Formed{+form}:
      cons_some(String, Quick.formed(form, Json.as_str(json)),
        Quick.read(S.Formed{form}, more), hh)
    case S.Whole{+low, +high}:
      cons_some(U32, Quick.whole(low, high, Json.as_num(json)),
        Quick.read(S.Whole{low, high}, more), hh)
    case S.Signed{+low, +high}:
      cons_some(N.Int, Quick.signed(low, high, Json.as_num(json)),
        Quick.read(S.Signed{low, high}, more), hh)
    case S.Dec{}:
      cons_some(S.Decimal, Quick.decimal(Json.as_num(json)),
        Quick.read(S.Dec{}, more), hh)
    case S.Flag{}:
      cons_some(Bool, Json.as_bool(json),
        Quick.read(S.Flag{}, more), hh)
    case S.Obj{}:
      cons_some(Value.Json, Quick.when(Value.Json, Json.is_obj(json), Some{json}),
        Quick.read(S.Obj{}, more), hh)
    case S.Any{}:
      cons_some(Value.Json, Some{json},
        Quick.read(S.Any{}, more), hh)
    case S.Many{+of}:
      cons_some(List<&2, S.Of(of)>, Quick.when(List<&2, S.Of(of)>, Json.is_arr(json),
        Quick.read(of, Json.items(json))),
        Quick.read(S.Many{of}, more), hh)
    case S.Opt{+of}:
      cons_some(Maybe<&2, S.Of(of)>, Quick.perhaps(S.Of(of), Quick.read(of, Quick.unless.null(json))),
        Quick.read(S.Opt{of}, more), hh)
    case S.Named{+name, +of}:
      cons_some(S.Of(of), Quick.first(S.Of(of), Quick.read(of, [json])),
        Quick.read(S.Named{name, of}, more), hh)
    case S.Strict{+of}:
      cons_some(S.Of(of), Quick.when(S.Of(of), Check.known(json, Declared.names(of)),
          Quick.first(S.Of(of), Quick.read(of, [json]))),
        Quick.read(S.Strict{of}, more), hh)
    case S.Dict{+of}:
      +members = {Json.members(json) : List<&2, Value.Member()>}
      cons_some(S.Of(S.Dict{of}), Quick.when(S.Of(S.Dict{of}),
          Bool.and(Json.is_obj(json), Quick.none(Dict.twice(members))),
          Quick.zipped(S.Of(of), S.keys(Value.Json, members), Quick.read(of, S.items(Value.Json, members)))),
        Quick.read(S.Dict{of}, more), hh)
    case S.End{}:
      cons_some(Unit, Quick.when(Unit, Json.is_obj(json), Some{Unit{}}),
        Quick.read(S.End{}, more), hh)
    case S.Row{+name, +says, +presence, +of, +rest}:
      cons_some(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Quick.clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
          Check.repeated(Nil{}, json, name),
          Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
            Quick.held(presence, S.Of(of), Quick.read(of,
              Quick.given(S.sent(presence, of), Check.member(json, name)))),
            Quick.first(S.Of(rest), Quick.read(rest, [json])))),
        Quick.read(S.Row{name, says, presence, of, rest}, more), hh)

# what was read past what there was to tell: there was nothing
law clean_told:
  for -A: Data
  for +errors: List<&2, Value.Json>
  for +got: Maybe<&2, A>
  for +value: A
  for +hh: {Quick.clean(A, errors, got) == Some{value} : Maybe<&2, A>}
  {errors == Nil{} : List<&2, Value.Json>}

# by the cases of errors
def clean_told(A, errors, got, value, hh):
  match errors:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      Empty.absurd({x <> xs == Nil{} : List<&2, Value.Json>},
        Bools.impossible(Equal.cong(Maybe<&2, A>, Bool,
          m => Turns.some(A, m), None{}, Some{value}, hh)))

# and the value is what was there
law clean_got:
  for -A: Data
  for +errors: List<&2, Value.Json>
  for +got: Maybe<&2, A>
  for +value: A
  for +hh: {Quick.clean(A, errors, got) == Some{value} : Maybe<&2, A>}
  {got == Some{value} : Maybe<&2, A>}

# by the cases of errors
def clean_got(A, errors, got, value, hh):
  match errors:
    case Nil{}:
      hh
    case Con{_, _}:
      Empty.absurd({got == Some{value} : Maybe<&2, A>},
        Bools.impossible(Equal.cong(Maybe<&2, A>, Bool,
          m => Turns.some(A, m), None{}, Some{value}, hh)))

# whether a list has something: false of one that has nothing
def silent(errors: List<&2, Value.Json>) -> Bool:  # noqa: L001 only proofs read it
  match errors:
    case Nil{}:
      False{}
    case _:
      True{}

# by the cases of value, and of what is second
law once_anywhere.got:
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +hh: {Check.twice(Nil{}, got) == Nil{} : List<&2, Value.Json>}
  {Check.twice(way, got) == Nil{} : List<&2, Value.Json>}

# nothing second, nothing told
def once_anywhere.got(way, got, hh):
  match got:
    case None{}:
      {==}
    case Some{+value}:
      Empty.absurd({Check.twice(way, Some{value}) == Nil{}
        : List<&2, Value.Json>}, Bools.impossible(Equal.cong(
          List<&2, Value.Json>, Bool, x => silent(x), Nil{},
          Check.twice(Nil{}, Some{value}),
          Equal.sym(List<&2, Value.Json>, Check.twice(Nil{}, Some{value}),
            Nil{}, hh))))

# nothing is told at one way when nothing is at another
law once_anywhere:
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +name: String
  for +hh: {Check.repeated(Nil{}, value, name) == Nil{} : List<&2, Value.Json>}
  {Check.repeated(way, value, name) == Nil{} : List<&2, Value.Json>}

# by the cases of value
def once_anywhere(way, value, name, hh):
  match value:
    case Value.JObj{+members}:
      once_anywhere.got(way, Check.second(members, name), hh)
    case Value.JNull{}:
      {==}
    case Value.JBool{_}:
      {==}
    case Value.JNum{_}:
      {==}
    case Value.JStr{_}:
      {==}
    case Value.JArr{_}:
      {==}
    case Value.JNil{}:
      {==}
    case Value.JCons{_, _}:
      {==}
    case Value.JPair{_, _, _}:
      {==}
    case Value.JSpan{_, _}:
      {==}
    case Value.JBind{_, _, _, _}:
      {==}

# what there is of a value that may be null is the same
law pick_same:
  for +null: Bool
  for +way: List<&2, Value.Json>
  for +json: Value.Json
  {RoundTrip.values.of(Bool.pick(List<&2, Check.At>, null, Nil{},
    [Check.At{way, json}])) == Bool.pick(List<&2, Value.Json>, null, Nil{},
      [json]) : List<&2, Value.Json>}

# by the cases of null
def pick_same(null, _way, _json):
  match null:
    case True{}:
      {==}
    case False{}:
      {==}

# so is what there is of a field
law given_same:
  for +presence: S.Presence
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  {RoundTrip.values.of(Check.given(presence, way, got))
    == Quick.given(presence, got) : List<&2, Value.Json>}

# by the cases of presence and got, with pick_same
def given_same(presence, way, got):
  match presence got:
    case S.Optional{} Some{+json}:
      pick_same(Check.is_null(json), way, json)
    case S.Needed{} Some{_}:
      {==}
    case S.Or{_} Some{_}:
      {==}
    case S.Or{_} None{}:
      {==}
    case S.Omittable{} Some{_}:
      {==}
    case S.Omittable{} None{}:
      {==}
    case S.Optional{} None{}:
      {==}
    case S.Needed{} None{}:
      {==}

# a field that was read was not missing
law not_lacking:
  for +presence: S.Presence
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +input: Value.Json
  for +value: S.Held(presence, S.Of(shape))
  for +hh: {Quick.held(presence, S.Of(shape),
    Quick.read(shape, Quick.given(S.sent(presence, shape), got))) == Some{value}
    : Maybe<&2, S.Held(presence, S.Of(shape))>}
  {Check.lacking(presence, way, got, input) == Nil{} : List<&2, Value.Json>}

# by the cases of presence and got, with none_read
def not_lacking(presence, shape, way, got, input, value, hh):
  match presence got:
    case S.Optional{} Some{_}:
      {==}
    case S.Needed{} Some{_}:
      {==}
    case S.Or{_} Some{_}:
      {==}
    case S.Or{_} None{}:
      {==}
    case S.Omittable{} Some{_}:
      {==}
    case S.Omittable{} None{}:
      {==}
    case S.Optional{} None{}:
      {==}
    case S.Needed{} None{}:
      Empty.absurd({[Check.missing(way, input)] == Nil{}
        : List<&2, Value.Json>}, not_none(S.Of(shape), value,
          Equal.trans(Maybe<&2, S.Of(shape)>, None{},
            Quick.first(S.Of(shape), Quick.read(shape, Nil{})), Some{value},
            Equal.cong(Maybe<&2, List<&2, S.Of(shape)>>, Maybe<&2, S.Of(shape)>,
              xx => Quick.first(S.Of(shape), xx), Some{Nil{}},
              Quick.read(shape, Nil{}),
              Equal.sym(Maybe<&2, List<&2, S.Of(shape)>>,
                Quick.read(shape, Nil{}), Some{Nil{}}, none_read(shape))), hh)))

# nor is it told of, whatever it is in
law none_told:
  for +is_obj: Bool
  for +errors: List<&2, Value.Json>
  for +none: {errors == Nil{} : List<&2, Value.Json>}
  {Bool.pick(List<&2, Value.Json>, is_obj, errors, Nil{}) == Nil{}
    : List<&2, Value.Json>}

# by the cases of is_obj
def none_told(is_obj, errors, none):
  match is_obj:
    case True{}:
      none
    case False{}:
      {==}

# a list is not told of as none
law list_told:
  for +json: Value.Json
  for +way: List<&2, Value.Json>
  for +hh: {Json.is_arr(json) == True{} : Bool}
  {Check.not.list(Check.At{way, json}) == Nil{} : List<&2, Value.Json>}

# by rewriting one side into the other
def list_told(json, way, hh):
  %Equal.sym(Bool, Json.is_arr(json), True{}, hh) :
    {Check.none.if(_, _u => Check.errors.of(Unit, Check.refuse(Unit, "list_type",
      "a valid list", Check.At{way, json}))) == Nil{} : List<&2, Value.Json>}
  {==}

# what was read of a field is what there was to read of it
law given_read:
  for +presence: S.Presence
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +value: S.Held(presence, S.Of(shape))
  for +hh: {Quick.held(presence, S.Of(shape),
    Quick.read(shape, Quick.given(S.sent(presence, shape), got))) == Some{value}
    : Maybe<&2, S.Held(presence, S.Of(shape))>}
  {Quick.read(shape, RoundTrip.values.of(Check.given(S.sent(presence, shape), way, got)))
    == Some{S.held(presence, S.Of(shape), value)}
    : Maybe<&2, List<&2, S.Of(shape)>>}

# from given_same and held_back
def given_read(presence, shape, way, got, value, hh):
  %Equal.sym(List<&2, Value.Json>,
    RoundTrip.values.of(Check.given(S.sent(presence, shape), way, got)),
    Quick.given(S.sent(presence, shape), got), given_same(S.sent(presence, shape), way, got)) :
    {Quick.read(shape, _) == Some{S.held(presence, S.Of(shape), value)}
      : Maybe<&2, List<&2, S.Of(shape)>>}
  held_back(presence, S.Of(shape),
    Quick.read(shape, Quick.given(S.sent(presence, shape), got)), value, hh)

# the values that are read quickly are as many as there is JSON for
law quick_many:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +values: List<&2, S.Of(shape)>
  for +hh: {Quick.read(shape, RoundTrip.values.of(ats)) == Some{values}
    : Maybe<&2, List<&2, S.Of(shape)>>}
  {Defs.as_many(S.Of(shape), ats, values) == True{} : Bool}

# by induction on the values, a case for each shape
def quick_many(shape, ats, values, hh):
  match shape ats values:
    case shape Nil{} Nil{}:
      {==}
    case shape Nil{} Con{+value, +more}:
      Empty.absurd({Defs.as_many(S.Of(shape), Nil{}, value <> more) == True{} : Bool},
        Bools.impossible(Equal.trans(Bool, False{},
          has_one(S.Of(shape), Quick.read(shape, Nil{})), True{},
          Equal.cong(Maybe<&2, List<&2, S.Of(shape)>>, Bool,
            xx => has_one(S.Of(shape), xx), Some{Nil{}},
            Quick.read(shape, Nil{}),
            Equal.sym(Maybe<&2, List<&2, S.Of(shape)>>, Quick.read(shape, Nil{}), Some{Nil{}}, none_read(shape))),
          Equal.cong(Maybe<&2, List<&2, S.Of(shape)>>, Bool,
            xx => has_one(S.Of(shape), xx), Quick.read(shape, Nil{}),
            Some{value <> more}, hh))))
    case shape Con{Check.At{+way, +json}, +ats} Nil{}:
      Empty.absurd({Defs.as_many(S.Of(shape), Check.At{way, json} <> ats, Nil{}) == True{} : Bool},
        some_read(shape, json, RoundTrip.values.of(ats), hh))
    case S.Str{} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Str{}, ats, more, cons_more(String,
        Json.as_str(json),
        Quick.read(S.Str{}, RoundTrip.values.of(ats)), value, more, hh))
    case S.One{+names} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.One{names}, ats, more, cons_more(String,
        Quick.one(names, Json.as_str(json)),
        Quick.read(S.One{names}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Formed{+form} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Formed{form}, ats, more, cons_more(String,
        Quick.formed(form, Json.as_str(json)),
        Quick.read(S.Formed{form}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Whole{+low, +high} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Whole{low, high}, ats, more, cons_more(U32,
        Quick.whole(low, high, Json.as_num(json)),
        Quick.read(S.Whole{low, high}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Signed{+low, +high} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Signed{low, high}, ats, more, cons_more(N.Int,
        Quick.signed(low, high, Json.as_num(json)),
        Quick.read(S.Signed{low, high}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Dec{} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Dec{}, ats, more, cons_more(S.Decimal,
        Quick.decimal(Json.as_num(json)),
        Quick.read(S.Dec{}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Flag{} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Flag{}, ats, more, cons_more(Bool,
        Json.as_bool(json),
        Quick.read(S.Flag{}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Obj{} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Obj{}, ats, more, cons_more(Value.Json,
        Quick.when(Value.Json, Json.is_obj(json), Some{json}),
        Quick.read(S.Obj{}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Any{} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Any{}, ats, more, cons_more(Value.Json,
        Some{json},
        Quick.read(S.Any{}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Many{+of} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Many{of}, ats, more, cons_more(List<&2, S.Of(of)>,
        Quick.when(List<&2, S.Of(of)>, Json.is_arr(json),
          Quick.read(of, Json.items(json))),
        Quick.read(S.Many{of}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Opt{+of} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Opt{of}, ats, more, cons_more(Maybe<&2, S.Of(of)>,
        Quick.perhaps(S.Of(of), Quick.read(of, Quick.unless.null(json))),
        Quick.read(S.Opt{of}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Named{+name, +of} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Named{name, of}, ats, more, cons_more(S.Of(of),
        Quick.first(S.Of(of), Quick.read(of, [json])),
        Quick.read(S.Named{name, of}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Strict{+of} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Strict{of}, ats, more, cons_more(S.Of(of),
        Quick.when(S.Of(of), Check.known(json, Declared.names(of)),
            Quick.first(S.Of(of), Quick.read(of, [json]))),
        Quick.read(S.Strict{of}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Dict{+of} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
      +members = {Json.members(json) : List<&2, Value.Member()>}
            quick_many(S.Dict{of}, ats, more, cons_more(S.Of(S.Dict{of}),
        Quick.when(S.Of(S.Dict{of}),
            Bool.and(Json.is_obj(json), Quick.none(Dict.twice(members))),
            Quick.zipped(S.Of(of), S.keys(Value.Json, members), Quick.read(of, S.items(Value.Json, members)))),
        Quick.read(S.Dict{of}, RoundTrip.values.of(ats)), value, more, hh))
    case S.End{} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.End{}, ats, more, cons_more(Unit,
        Quick.when(Unit, Json.is_obj(json), Some{Unit{}}),
        Quick.read(S.End{}, RoundTrip.values.of(ats)), value, more, hh))
    case S.Row{+name, +says, +presence, +of, +rest} Con{Check.At{+way, +json}, +ats} Con{+value, +more}:
            quick_many(S.Row{name, says, presence, of, rest}, ats, more, cons_more(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Quick.clean(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
            Check.repeated(Nil{}, json, name),
            Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
              Quick.held(presence, S.Of(of), Quick.read(of,
                Quick.given(S.sent(presence, of), Check.member(json, name)))),
              Quick.first(S.Of(rest), Quick.read(rest, [json])))),
        Quick.read(S.Row{name, says, presence, of, rest}, RoundTrip.values.of(ats)), value, more, hh))

# the values of a map's members, with the ways left out, are its members' values
def entries_values(
  members: List<&2, Value.Member()>,
  +way: List<&2, Value.Json>
) -> {RoundTrip.values.of(Check.entries(members, way)) == S.items(Value.Json, members) : List<&2, Value.Json>}:
  match members:
    case Nil{}:
      {==}
    case Con{Tuple{+name, +value}, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, xs => value <> xs,
        RoundTrip.values.of(Check.entries(more, way)), S.items(Value.Json, more), entries_values(more, way))

# a list with no member is the empty one
def none_is(
  members: List<&2, Value.Member()>,
  none: {Quick.none(members) == True{} : Bool}
) -> {members == [] : List<&2, Value.Member()>}:
  match members:
    case Nil{}:
      {==}
    case Con{+member, +more}:
      Empty.absurd({member <> more == [] : List<&2, Value.Member()>}, Bools.impossible(none))

# the members of what is at a place
def mem(at: Check.At) -> List<&2, Value.Member()>:  # noqa: L001 only proofs read it
  Json.members(Check.value.of(at))

# an object, and no name to tell of
def Silent(+at: Check.At) -> Type:  # noqa: L001 only proofs read it
  {Check.not.map(at) == [] : List<&2, Value.Json>}
    & {Check.doubled(Dict.twice(mem(at)), Check.way.of(at)) == [] : List<&2, Value.Json>}

# names and values put together are taken apart as they were
def Whole(of: S.Shape, +names: List<&2, String>, +values: List<&2, S.Of(of)>) -> Type:  # noqa: L001 only proofs read it
  {S.keys(S.Of(of), S.zip(S.Of(of), names, values)) == names : List<&2, String>}
    & {S.items(S.Of(of), S.zip(S.Of(of), names, values)) == values : List<&2, S.Of(of)>}

# what a map that is read quickly says of what is at a place
def Parts(  # noqa: L001 only proofs read it
  of: S.Shape,
  +at: Check.At,
  +value: List<&2, S.Named.value(S.Of(of))>
) -> Type:
  (({Check.not.map(at) == [] : List<&2, Value.Json>}
    & {S.keys(Value.Json, mem(at)) == S.keys(S.Of(of), value) : List<&2, String>})
    & {Check.doubled(Dict.twice(mem(at)), Check.way.of(at)) == [] : List<&2, Value.Json>})
    & Reads.Reads(of, S.items(S.Of(of), value), Check.entries(mem(at), Check.way.of(at)))

# whatever is read quickly of this shape here says what was read
def Quickly(of: S.Shape, +ats: List<&2, Check.At>) -> Type:  # noqa: L001 only proofs read it
  @+values: List<&2, S.Of(of)> ->
    @+read: {Quick.read(of, RoundTrip.values.of(ats)) == Some{values} : Maybe<&2, List<&2, S.Of(of)>>} ->
    Reads.Reads(of, values, ats)

# what a map's members' values read, named, is the map that was read
def dict_named(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +at: Check.At,
  +value: List<&2, S.Named.value(S.Of(of))>,
  +values: List<&2, S.Of(of)>,
  silent: Silent(at),
  +same: {S.zip(S.Of(of), S.keys(Value.Json, mem(at)), values) == value : List<&2, S.Named.value(S.Of(of))>},
  inner: Reads.Reads(of, values, Check.entries(mem(at), Check.way.of(at))),
  whole: Whole(of, S.keys(Value.Json, mem(at)), values)
) -> Parts(of, at, value):
  (object, quiet) = silent
  (keys, items) = whole
  +members = {mem(at) : List<&2, Value.Member()>}
  +way = {Check.way.of(at) : List<&2, Value.Json>}
  +zipped = {S.zip(S.Of(of), S.keys(Value.Json, members), values) : List<&2, S.Named.value(S.Of(of))>}
  +names = {Equal.trans(List<&2, String>, S.keys(Value.Json, members), S.keys(S.Of(of), zipped),
      S.keys(S.Of(of), value),
      Equal.sym(List<&2, String>, S.keys(S.Of(of), zipped), S.keys(Value.Json, members), keys),
      Equal.cong(List<&2, S.Named.value(S.Of(of))>, List<&2, String>, xs => S.keys(S.Of(of), xs), zipped, value, same))
    : {S.keys(Value.Json, members) == S.keys(S.Of(of), value) : List<&2, String>}}
  +held = {Equal.trans(List<&2, S.Of(of)>, values, S.items(S.Of(of), zipped), S.items(S.Of(of), value),
      Equal.sym(List<&2, S.Of(of)>, S.items(S.Of(of), zipped), values, items),
      Equal.cong(List<&2, S.Named.value(S.Of(of))>, List<&2, S.Of(of)>, xs => S.items(S.Of(of), xs),
        zipped, value, same))
    : {values == S.items(S.Of(of), value) : List<&2, S.Of(of)>}}
  (((object, names), quiet),
    %held : Reads.Reads(of, _, Check.entries(members, way))
    inner)

# two that are so and a third, grouped to the right
def regroup(-A: Type, -B: Type, -C: Type, pair: A & B, three: C) -> A & (B & C):  # noqa: L001 only proofs read it
  (one, two) = pair
  (one, (two, three))

# the values of the members of what is at a place, read quickly
def quickly.at(of: S.Shape, +at: Check.At) -> Maybe<&2, List<&2, S.Of(of)>>:
  Quick.read(of, RoundTrip.values.of(Check.entries(mem(at), Check.way.of(at))))

# those values, after the names at that place
def zipped.at(
  of: S.Shape,
  +at: Check.At,
  got: Maybe<&2, List<&2, S.Of(of)>>
) -> Maybe<&2, List<&2, S.Named.value(S.Of(of))>>:
  Quick.zipped(S.Of(of), S.keys(Value.Json, mem(at)), got)

# by whether the members' values were read
def dict_got(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +at: Check.At,
  +value: List<&2, S.Named.value(S.Of(of))>,
  got: Maybe<&2, List<&2, S.Of(of)>>,
  +was: {quickly.at(of, at) == got : Maybe<&2, List<&2, S.Of(of)>>},
  silent: Silent(at),
  +named: {zipped.at(of, at, got) == Some{value} : Maybe<&2, List<&2, S.Named.value(S.Of(of))>>},
  next: Quickly(of, Check.entries(mem(at), Check.way.of(at)))
) -> Parts(of, at, value):
  match got:
    case None{}:
      Empty.absurd(Parts(of, at, value), not_none(List<&2, S.Named.value(S.Of(of))>, value, named))
    case Some{+values}:
      +zipped = {S.zip(S.Of(of), S.keys(Value.Json, mem(at)), values) : List<&2, S.Named.value(S.Of(of))>}
      +same = {Equal.cong(Maybe<&2, List<&2, S.Named.value(S.Of(of))>>, List<&2, S.Named.value(S.Of(of))>,
          xx => Maybe.default(&2, List<&2, S.Named.value(S.Of(of))>, xx, []), Some{zipped}, Some{value}, named)
        : {zipped == value : List<&2, S.Named.value(S.Of(of))>}}
      dict_named(of, at, value, values, silent, same, next(values, was),
        Map.zip_whole(S.Of(of), mem(at), values, Check.way.of(at),
          quick_many(of, Check.entries(mem(at), Check.way.of(at)), values, was)))

# JSON that is read quickly says what was read
law quick_reads:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +values: List<&2, S.Of(shape)>
  for +hh: {Quick.read(shape, RoundTrip.values.of(ats)) == Some{values}
    : Maybe<&2, List<&2, S.Of(shape)>>}
  Reads.Reads(shape, values, ats)

# by induction on shape, ats and values
def quick_reads(shape, ats, values, hh):
  match shape ats values:
    case shape Nil{} Nil{}:
      RoundTrip.reads_nothing(shape)
    case shape Nil{} Con{+value, +more}:
      Empty.absurd(Reads.Reads(shape, value <> more, Nil{}),
        Bools.impossible(Equal.trans(Bool, False{},
          has_one(S.Of(shape), Quick.read(shape, Nil{})), True{},
          Equal.cong(Maybe<&2, List<&2, S.Of(shape)>>, Bool,
            xx => has_one(S.Of(shape), xx), Some{Nil{}},
            Quick.read(shape, Nil{}),
            Equal.sym(Maybe<&2, List<&2, S.Of(shape)>>,
              Quick.read(shape, Nil{}), Some{Nil{}}, none_read(shape))),
          Equal.cong(Maybe<&2, List<&2, S.Of(shape)>>, Bool,
            xx => has_one(S.Of(shape), xx), Quick.read(shape, Nil{}),
            Some{value <> more}, hh))))
    case shape Con{Check.At{+way, +json}, +ats} Nil{}:
      Empty.absurd(Reads.Reads(shape, Nil{}, Check.At{way, json} <> ats),
        some_read(shape, json, RoundTrip.values.of(ats), hh))
    case S.Str{} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Json.as_str(json)
        : Maybe<&2, String>}
      +rest_of = {Quick.read(S.Str{}, left)
        : Maybe<&2, List<&2, String>>}
      +one = cons_one(String, this, rest_of, value, more, hh)
      (text_reads(json, way, value, one), quick_reads(S.Str{}, ats, more,
        cons_more(String, this, rest_of, value, more, hh)))
    case S.One{+names} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Quick.one(names, Json.as_str(json))
        : Maybe<&2, String>}
      +rest_of = {Quick.read(S.One{names}, left)
        : Maybe<&2, List<&2, String>>}
      +one = cons_one(String, this, rest_of, value, more, hh)
      (one_reads.of(names, Json.as_str(json), Check.At{way, json}, value, one), quick_reads(S.One{names}, ats, more,
        cons_more(String, this, rest_of, value, more, hh)))
    case S.Formed{+form} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Quick.formed(form, Json.as_str(json))
        : Maybe<&2, String>}
      +rest_of = {Quick.read(S.Formed{form}, left)
        : Maybe<&2, List<&2, String>>}
      +one = cons_one(String, this, rest_of, value, more, hh)
      (formed_reads.of(form, Json.as_str(json), Check.At{way, json}, value, one), quick_reads(S.Formed{form}, ats, more,
        cons_more(String, this, rest_of, value, more, hh)))
    case S.Whole{+low, +high} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Quick.whole(low, high, Json.as_num(json))
        : Maybe<&2, U32>}
      +rest_of = {Quick.read(S.Whole{low, high}, left)
        : Maybe<&2, List<&2, U32>>}
      +one = cons_one(U32, this, rest_of, value, more, hh)
      (whole_reads(low, high, json, way, value, one), quick_reads(S.Whole{low, high}, ats, more,
        cons_more(U32, this, rest_of, value, more, hh)))
    case S.Signed{+low, +high} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Quick.signed(low, high, Json.as_num(json))
        : Maybe<&2, N.Int>}
      +rest_of = {Quick.read(S.Signed{low, high}, left)
        : Maybe<&2, List<&2, N.Int>>}
      +one = cons_one(N.Int, this, rest_of, value, more, hh)
      (signed_reads(low, high, json, way, value, one), quick_reads(S.Signed{low, high}, ats, more,
        cons_more(N.Int, this, rest_of, value, more, hh)))
    case S.Dec{} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Quick.decimal(Json.as_num(json))
        : Maybe<&2, S.Decimal>}
      +rest_of = {Quick.read(S.Dec{}, left)
        : Maybe<&2, List<&2, S.Decimal>>}
      +one = cons_one(S.Decimal, this, rest_of, value, more, hh)
      (decimal_reads(json, way, value, one), quick_reads(S.Dec{}, ats, more,
        cons_more(S.Decimal, this, rest_of, value, more, hh)))
    case S.Flag{} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Json.as_bool(json)
        : Maybe<&2, Bool>}
      +rest_of = {Quick.read(S.Flag{}, left)
        : Maybe<&2, List<&2, Bool>>}
      +one = cons_one(Bool, this, rest_of, value, more, hh)
      (flag_reads(json, way, value, one), quick_reads(S.Flag{}, ats, more,
        cons_more(Bool, this, rest_of, value, more, hh)))
    case S.Obj{} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Quick.when(Value.Json, Json.is_obj(json), Some{json})
        : Maybe<&2, Value.Json>}
      +rest_of = {Quick.read(S.Obj{}, left)
        : Maybe<&2, List<&2, Value.Json>>}
      +one = cons_one(Value.Json, this, rest_of, value, more, hh)
      (object_reads(json, way, value, one), quick_reads(S.Obj{}, ats, more,
        cons_more(Value.Json, this, rest_of, value, more, hh)))
    case S.Any{} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Some{json}
        : Maybe<&2, Value.Json>}
      +rest_of = {Quick.read(S.Any{}, left)
        : Maybe<&2, List<&2, Value.Json>>}
      +one = cons_one(Value.Json, this, rest_of, value, more, hh)
      (some_same(Value.Json, json, value, one), quick_reads(S.Any{}, ats, more,
        cons_more(Value.Json, this, rest_of, value, more, hh)))
    case S.Many{+of} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Quick.when(List<&2, S.Of(of)>, Json.is_arr(json),
        Quick.read(of, Json.items(json)))
        : Maybe<&2, List<&2, S.Of(of)>>}
      +rest_of = {Quick.read(S.Many{of}, left)
        : Maybe<&2, List<&2, List<&2, S.Of(of)>>>}
      +one = cons_one(List<&2, S.Of(of)>, this, rest_of, value, more, hh)
      (list_told(json, way, when_so(List<&2, S.Of(of)>, Json.is_arr(json),
        Quick.read(of, Json.items(json)), value, one)),
        (quick_reads(of, Check.numbered(Json.items(json), way, 0), value,
          Equal.trans(Maybe<&2, List<&2, S.Of(of)>>, Quick.read(of,
            RoundTrip.values.of(Check.numbered(Json.items(json), way, 0))),
            Quick.read(of, Json.items(json)), Some{value},
            Equal.cong(List<&2, Value.Json>, Maybe<&2, List<&2, S.Of(of)>>,
              xx => Quick.read(of, xx),
              RoundTrip.values.of(Check.numbered(Json.items(json), way, 0)),
              Json.items(json),
              RoundTrip.numbered_same(Json.items(json), way, 0)),
            when_got(List<&2, S.Of(of)>, Json.is_arr(json),
              Quick.read(of, Json.items(json)), value, one))),
        quick_reads(S.Many{of}, ats, more,
        cons_more(List<&2, S.Of(of)>, this, rest_of, value, more, hh))))
    case S.Opt{+of} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Quick.perhaps(S.Of(of), Quick.read(of, Quick.unless.null(json)))
        : Maybe<&2, Maybe<&2, S.Of(of)>>}
      +rest_of = {Quick.read(S.Opt{of}, left)
        : Maybe<&2, List<&2, Maybe<&2, S.Of(of)>>>}
      +one = cons_one(Maybe<&2, S.Of(of)>, this, rest_of, value, more, hh)
      +null = {Check.unless.null(Check.At{way, json}) : List<&2, Check.At>}
      (quick_reads(of, null, S.some(S.Of(of), value),
        Equal.trans(Maybe<&2, List<&2, S.Of(of)>>,
          Quick.read(of, RoundTrip.values.of(null)),
          Quick.read(of, Quick.unless.null(json)), Some{S.some(S.Of(of), value)},
          Equal.cong(List<&2, Value.Json>, Maybe<&2, List<&2, S.Of(of)>>,
            xx => Quick.read(of, xx), RoundTrip.values.of(null),
            Quick.unless.null(json),
            pick_same(Check.is_null(json), way, json)),
          perhaps_back(S.Of(of), Quick.read(of, Quick.unless.null(json)), value,
            one))),
        quick_reads(S.Opt{of}, ats, more,
        cons_more(Maybe<&2, S.Of(of)>, this, rest_of, value, more, hh)))
    case S.Named{+name, +of} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Quick.first(S.Of(of), Quick.read(of, [json]))
        : Maybe<&2, S.Of(of)>}
      +rest_of = {Quick.read(S.Named{name, of}, left)
        : Maybe<&2, List<&2, S.Of(of)>>}
      +one = cons_one(S.Of(of), this, rest_of, value, more, hh)
      (quick_reads(of, [Check.At{way, json}], [value],
        first_back(S.Of(of), Quick.read(of, [json]), value, one)),
        quick_reads(S.Named{name, of}, ats, more,
        cons_more(S.Of(of), this, rest_of, value, more, hh)))
    case S.Strict{+of} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +known = {Check.known(json, Declared.names(of)) : Bool}
      +first = {Quick.first(S.Of(of), Quick.read(of, [json])) : Maybe<&2, S.Of(of)>}
      +this = {Quick.when(S.Of(of), known, first) : Maybe<&2, S.Of(of)>}
      +rest_of = {Quick.read(S.Strict{of}, left)
        : Maybe<&2, List<&2, S.Of(of)>>}
      +one = cons_one(S.Of(of), this, rest_of, value, more, hh)
      (when_so(S.Of(of), known, first, value, one),
        (quick_reads(of, [Check.At{way, json}], [value],
          first_back(S.Of(of), Quick.read(of, [json]), value,
            when_got(S.Of(of), known, first, value, one))),
        quick_reads(S.Strict{of}, ats, more,
          cons_more(S.Of(of), this, rest_of, value, more, hh))))
    case S.Dict{+of} Con{Check.At{+way, +json}, +ats}
      Con{+value, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +members = {Json.members(json) : List<&2, Value.Member()>}
      +known = {Bool.and(Json.is_obj(json), Quick.none(Dict.twice(members))) : Bool}
      +first = {Quick.zipped(S.Of(of), S.keys(Value.Json, members), Quick.read(of, S.items(Value.Json, members)))
        : Maybe<&2, S.Of(S.Dict{of})>}
      +this = {Quick.when(S.Of(S.Dict{of}), known, first) : Maybe<&2, S.Of(S.Dict{of})>}
      +rest_of = {Quick.read(S.Dict{of}, left) : Maybe<&2, List<&2, S.Of(S.Dict{of})>>}
      +one = cons_one(S.Of(S.Dict{of}), this, rest_of, value, more, hh)
      +both = when_so(S.Of(S.Dict{of}), known, first, value, one)
      +object = Bools.left(Json.is_obj(json), Quick.none(Dict.twice(members)), both)
      +alone = none_is(Dict.twice(members),
        Bools.right(Json.is_obj(json), Quick.none(Dict.twice(members)), both))
      +inner = {Check.entries(members, way) : List<&2, Check.At>}
      regroup((({Check.not.map(Check.At{way, json}) == [] : List<&2, Value.Json>}
          & {S.keys(Value.Json, members) == S.keys(S.Of(of), value) : List<&2, String>})
          & {Check.doubled(Dict.twice(members), way) == [] : List<&2, Value.Json>}),
        Reads.Reads(of, S.items(S.Of(of), value), inner), Reads.Reads(S.Dict{of}, more, ats),
        dict_got(of, Check.At{way, json}, value, Quick.read(of, RoundTrip.values.of(inner)), {==},
          (Equal.cong(Bool, List<&2, Value.Json>,
            xx => Check.none.if(xx, _u => Check.errors.of(Unit,
              Check.refuse(Unit, "dict_type", "a valid dictionary", Check.At{way, json}))),
            Json.is_obj(json), True{}, object),
          Equal.cong(List<&2, Value.Member()>, List<&2, Value.Json>, xx => Check.doubled(xx, way),
            Dict.twice(members), [], alone)),
          Equal.trans(Maybe<&2, S.Of(S.Dict{of})>,
            Quick.zipped(S.Of(of), S.keys(Value.Json, members), Quick.read(of, RoundTrip.values.of(inner))),
            first, Some{value},
            Equal.cong(List<&2, Value.Json>, Maybe<&2, S.Of(S.Dict{of})>,
              xx => Quick.zipped(S.Of(of), S.keys(Value.Json, members), Quick.read(of, xx)),
              RoundTrip.values.of(inner), S.items(Value.Json, members), entries_values(members, way)),
            when_got(S.Of(S.Dict{of}), known, first, value, one)),
          values => read => quick_reads(of, inner, values, read)),
        quick_reads(S.Dict{of}, ats, more, cons_more(S.Of(S.Dict{of}), this, rest_of, value, more, hh)))
    case S.End{} Con{Check.At{+way, +json}, +ats}
      Con{Unit{}, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +this = {Quick.when(Unit, Json.is_obj(json), Some{Unit{}})
        : Maybe<&2, Unit>}
      +rest_of = {Quick.read(S.End{}, left)
        : Maybe<&2, List<&2, Unit>>}
      +one = cons_one(Unit, this, rest_of, Unit{}, more, hh)
      %Equal.sym(Bool, Json.is_obj(json), True{},
        when_so(Unit, Json.is_obj(json), Some{Unit{}}, Unit{}, one)) :
        {Check.none.if(_, _u => Check.no.record(Check.At{way, json})) == Nil{}
          : List<&2, Value.Json>} & Reads.Reads(S.End{}, more, ats)
      ({==}, quick_reads(S.End{}, ats, more,
        cons_more(Unit, this, rest_of, Unit{}, more, hh)))
    case S.Row{+name, +says, +presence, +of, +rest} Con{Check.At{+way, +json}, +ats}
      Con{Tuple{+value, +others}, +more}:
      +left = {RoundTrip.values.of(ats) : List<&2, Value.Json>}
      +pair = {Quick.both(S.Held(presence, S.Of(of)), S.Of(rest),
        Quick.held(presence, S.Of(of), Quick.read(of,
          Quick.given(S.sent(presence, of), Check.member(json, name)))),
        Quick.first(S.Of(rest), Quick.read(rest, [json])))
        : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      +twice = {Check.repeated(Nil{}, json, name) : List<&2, Value.Json>}
      +this = {Quick.clean(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, twice, pair)
        : Maybe<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      +rest_of = {Quick.read(S.Row{name, says, presence, of, rest}, left)
        : Maybe<&2, List<&2, Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>>}
      +was = cons_one(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        this, rest_of, (value, others), more, hh)
      +one = clean_got(
        Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, twice, pair,
        (value, others), was)
      +got = {Check.member(json, name) : Maybe<&2, Value.Json>}
      +deep = {Json.str(name) <> way : List<&2, Value.Json>}
      +field = {Quick.held(presence, S.Of(of), Quick.read(of,
        Quick.given(S.sent(presence, of), got))) : Maybe<&2, S.Held(presence, S.Of(of))>}
      +others_of = {Quick.first(S.Of(rest), Quick.read(rest, [json]))
        : Maybe<&2, S.Of(rest)>}
      +first = both_one(S.Held(presence, S.Of(of)), S.Of(rest), field, others_of,
        value, others, one)
      ((once_anywhere(deep, json, name, clean_told(
          Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>, twice,
          pair, (value, others), was)),
        none_told(Json.is_obj(json), Check.lacking(presence, deep, got, json),
          not_lacking(presence, of, deep, got, json, value, first))),
        (quick_reads(of, Check.given(S.sent(presence, of), deep, got),
          S.held(presence, S.Of(of), value),
          given_read(presence, of, deep, got, value, first)),
          (quick_reads(rest, [Check.At{way, json}], [others],
            first_back(S.Of(rest), Quick.read(rest, [json]), others,
              both_two(S.Held(presence, S.Of(of)), S.Of(rest), field, others_of,
                value, others, one))),
            quick_reads(S.Row{name, says, presence, of, rest}, ats, more,
              cons_more(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
                this, rest_of, (value, others), more, hh)))))

# a field, once it is known what was read quickly
law field_same.at:
  for +presence: S.Presence
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +input: Value.Json
  for +quick: Maybe<&2, S.Held(presence, S.Of(shape))>
  for +hh: {Quick.held(presence, S.Of(shape),
    Quick.read(shape, Quick.given(S.sent(presence, shape), got))) == quick
    : Maybe<&2, S.Held(presence, S.Of(shape))>}
  {Quick.else(S.Held(presence, S.Of(shape)), quick,
    _u => Check.field(presence, shape, way, got, input))
    == Check.field(presence, shape, way, got, input)
    : Check.Read<S.Held(presence, S.Of(shape))>}

def field_same.at(presence, shape, way, got, input, quick, hh):
  match quick:
    case None{}:
      {==}
    case Some{+value}:
      +ats = {Check.given(S.sent(presence, shape), way, got) : List<&2, Check.At>}
      +held = {S.held(presence, S.Of(shape), value) : List<&2, S.Of(shape)>}
      Equal.sym(Check.Read<S.Held(presence, S.Of(shape))>,
        Check.field(presence, shape, way, got, input), Check.Good{value},
        Reads.after_good(S.Held(presence, S.Of(shape)),
          Check.lacking(presence, way, got, input),
          Check.held(presence, S.Of(shape), Check.read(shape, ats)), value,
          not_lacking(presence, shape, way, got, input, value, hh),
          Reads.held_good(presence, S.Of(shape), value, Check.read(shape, ats),
            Reads.reads_good(shape, ats, held, quick_reads(shape, ats, held,
              given_read(presence, shape, way, got, value, hh))))))

# a value, once it is known what was read quickly
law value_same.at:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +json: Value.Json
  for +quick: Maybe<&2, S.Of(shape)>
  for +hh: {Quick.first(S.Of(shape), Quick.read(shape, [json])) == quick
    : Maybe<&2, S.Of(shape)>}
  {Quick.else(S.Of(shape), quick,
    _u => Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}])))
    == Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}]))
    : Check.Read<S.Of(shape)>}

def value_same.at(shape, way, json, quick, hh):
  match quick:
    case None{}:
      {==}
    case Some{+value}:
      +ats = {[Check.At{way, json}] : List<&2, Check.At>}
      Equal.sym(Check.Read<S.Of(shape)>,
        Check.first(S.Of(shape), Check.read(shape, ats)), Check.Good{value},
        Equal.cong(Check.Read<List<&2, S.Of(shape)>>, Check.Read<S.Of(shape)>,
          xx => Check.first(S.Of(shape), xx), Check.read(shape, ats),
          Check.Good{[value]},
          Reads.reads_good(shape, ats, [value], quick_reads(shape, ats, [value],
            first_back(S.Of(shape), Quick.read(shape, [json]), value, hh)))))
