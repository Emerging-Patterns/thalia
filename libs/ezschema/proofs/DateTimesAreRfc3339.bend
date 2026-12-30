# proofs of laws/DateTimesAreRfc3339.bend
import Base
import ../laws/DateTimesAreRfc3339.bend as Laws
import ../laws/defs/Moments.bend as Defs
import ../src/form.bend as Form
import ../src/facts/bools.bend as Bools
import ./lemmas/Words.bend as Words

# --- characters ---

# a character that is one of two that something isn't true of
def neither.on(
  ~f: U32 -> Bool,
  +x: U32,
  +b: U32,
  second: Bool,
  e: {U32.is_eq(x, b) == second : Bool},
  either: {second == True{} : Bool},
  no: {f(b) == False{} : Bool}
) -> {f(x) == False{} : Bool}:
  match second:
    case True{}:
      %Equal.sym(U32, x, b, Words.equal(x, b, e)) : {f(_) == False{} : Bool}
      no
    case False{}:
      Empty.absurd({f(x) == False{} : Bool}, Bools.impossible(either))

def neither(
  ~f: U32 -> Bool,
  +x: U32,
  +a: U32,
  +b: U32,
  first: Bool,
  e: {U32.is_eq(x, a) == first : Bool},
  either: {Bool.or(first, U32.is_eq(x, b)) == True{} : Bool},
  noa: {f(a) == False{} : Bool},
  nob: {f(b) == False{} : Bool}
) -> {f(x) == False{} : Bool}:
  match first:
    case True{}:
      %Equal.sym(U32, x, a, Words.equal(x, a, e)) : {f(_) == False{} : Bool}
      noa
    case False{}:
      neither.on(~f, x, b, U32.is_eq(x, b), {==}, either, nob)

# --- what follows the seconds, written ---

# digits are passed over
def passed(
  more: String,
  +rest: String,
  +all: {Defs.digits(more) == True{} : Bool}
) -> {Form.undigited(String.append(more, rest)) == Form.undigited(rest) : String}:
  match more:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +more}:
      +digit = {Bools.left(U32.is_lt(U32.sub(x, 48), 10), Defs.digits(more), all)
        : {U32.is_lt(U32.sub(x, 48), 10) == True{} : Bool}}
      %Equal.sym(Bool, U32.is_lt(U32.sub(x, 48), 10), True{}, digit) :
        {Form.undigited.on(_, SCon{Chr{x}, String.append(more, rest)}, _u => Form.undigited(String.append(more, rest)))
          == Form.undigited(rest) : String}
      passed(more, rest, Bools.right(U32.is_lt(U32.sub(x, 48), 10), Defs.digits(more), all))

# the sign of an offset
def signed(
  +x: U32,
  +h1: Char,
  +h2: Char,
  +colon: Char,
  +m1: Char,
  +m2: Char,
  ok: {Defs.offsetted(Defs.Offset{Chr{x}, h1, h2, colon, m1, m2}) == True{} : Bool}
) -> {Bool.or(U32.is_eq(x, 43), U32.is_eq(x, 45)) == True{} : Bool}:
  Bools.left(Bool.or(U32.is_eq(x, 43), U32.is_eq(x, 45)), U32.is_eq(Defs.code(colon), 58),
    Bools.left(Bool.and(Bool.or(U32.is_eq(x, 43), U32.is_eq(x, 45)), U32.is_eq(Defs.code(colon), 58)),
      Defs.clock(h1, h2, m1, m2), ok))

# an offset starts with no digit
def offset_stops(
  zone: Defs.Offset,
  ok: {Defs.offsetted(zone) == True{} : Bool}
) -> {Form.undigited(Defs.offset(zone)) == Defs.offset(zone) : String}:
  match zone:
    case Defs.Utc{Chr{+x}}:
      +no = {neither(~(c => U32.is_lt(U32.sub(c, 48), 10)), x, 90, 122, U32.is_eq(x, 90), {==}, ok, {==}, {==})
        : {U32.is_lt(U32.sub(x, 48), 10) == False{} : Bool}}
      %Equal.sym(Bool, U32.is_lt(U32.sub(x, 48), 10), False{}, no) :
        {Form.undigited.on(_, SCon{Chr{x}, SNil{}}, _u => SNil{}) == SCon{Chr{x}, SNil{}} : String}
      {==}
    case Defs.Offset{Chr{+x}, +h1, +h2, +colon, +m1, +m2}:
      +no = {neither(~(c => U32.is_lt(U32.sub(c, 48), 10)), x, 43, 45, U32.is_eq(x, 43), {==},
          signed(x, h1, h2, colon, m1, m2, ok), {==}, {==})
        : {U32.is_lt(U32.sub(x, 48), 10) == False{} : Bool}}
      %Equal.sym(Bool, U32.is_lt(U32.sub(x, 48), 10), False{}, no) :
        {Form.undigited.on(_, SCon{Chr{x}, SCon{h1, SCon{h2, SCon{colon, SCon{m1, SCon{m2, SNil{}}}}}}},
          _u => Form.undigited(SCon{h1, SCon{h2, SCon{colon, SCon{m1, SCon{m2, SNil{}}}}}}))
          == SCon{Chr{x}, SCon{h1, SCon{h2, SCon{colon, SCon{m1, SCon{m2, SNil{}}}}}}} : String}
      {==}

# an offset that is one is taken
def offset_taken(
  zone: Defs.Offset,
  ok: {Defs.offsetted(zone) == True{} : Bool}
) -> {Form.zone(Defs.offset(zone)) == True{} : Bool}:
  match zone:
    case Defs.Utc{Chr{x}}:
      ok
    case Defs.Offset{Chr{sign}, Chr{h1}, Chr{h2}, Chr{colon}, Chr{m1}, Chr{m2}}:
      ok

# and after no fraction, which its first character doesn't start
def offset_ends(
  zone: Defs.Offset,
  +ok: {Defs.offsetted(zone) == True{} : Bool}
) -> {Form.ending(Defs.offset(zone)) == True{} : Bool}:
  match zone:
    case Defs.Utc{Chr{+x}}:
      +no = {neither(~(c => U32.is_eq(c, 46)), x, 90, 122, U32.is_eq(x, 90), {==}, ok, {==}, {==})
        : {U32.is_eq(x, 46) == False{} : Bool}}
      %Equal.sym(Bool, U32.is_eq(x, 46), False{}, no) :
        {Form.ending.on(_, Chr{x}, SNil{}) == True{} : Bool}
      offset_taken(Defs.Utc{Chr{x}}, ok)
    case Defs.Offset{Chr{+x}, +h1, +h2, +colon, +m1, +m2}:
      +no = {neither(~(c => U32.is_eq(c, 46)), x, 43, 45, U32.is_eq(x, 43), {==},
          signed(x, h1, h2, colon, m1, m2, ok), {==}, {==})
        : {U32.is_eq(x, 46) == False{} : Bool}}
      %Equal.sym(Bool, U32.is_eq(x, 46), False{}, no) :
        {Form.ending.on(_, Chr{x}, SCon{h1, SCon{h2, SCon{colon, SCon{m1, SCon{m2, SNil{}}}}}}) == True{} : Bool}
      offset_taken(Defs.Offset{Chr{x}, h1, h2, colon, m1, m2}, ok)

# what is after the seconds is taken
def after_taken(
  fraction: Defs.Fraction,
  +zone: Defs.Offset,
  +parted: {Defs.parted(fraction) == True{} : Bool},
  +ok: {Defs.offsetted(zone) == True{} : Bool}
) -> {Form.ending(Defs.after(fraction, zone)) == True{} : Bool}:
  match fraction:
    case Defs.NoFraction{}:
      offset_ends(zone, ok)
    case Defs.Fraction{Chr{+dot}, Chr{+first}, +more}:
      +point = {Bools.left(U32.is_eq(dot, 46), Bool.and(U32.is_lt(U32.sub(first, 48), 10), Defs.digits(more)), parted)
        : {U32.is_eq(dot, 46) == True{} : Bool}}
      +others = {Bools.right(U32.is_eq(dot, 46), Bool.and(U32.is_lt(U32.sub(first, 48), 10), Defs.digits(more)),
          parted)
        : {Bool.and(U32.is_lt(U32.sub(first, 48), 10), Defs.digits(more)) == True{} : Bool}}
      +digit = {Bools.left(U32.is_lt(U32.sub(first, 48), 10), Defs.digits(more), others)
        : {U32.is_lt(U32.sub(first, 48), 10) == True{} : Bool}}
      +all = {Bools.right(U32.is_lt(U32.sub(first, 48), 10), Defs.digits(more), others)
        : {Defs.digits(more) == True{} : Bool}}
      %Equal.sym(Bool, U32.is_eq(dot, 46), True{}, point) :
        {Form.ending.on(_, Chr{dot}, SCon{Chr{first}, String.append(more, Defs.offset(zone))}) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(U32.sub(first, 48), 10), True{}, digit) :
        {Bool.and(_, Form.zone(Form.undigited(String.append(more, Defs.offset(zone))))) == True{} : Bool}
      %Equal.sym(String, Form.undigited(String.append(more, Defs.offset(zone))), Form.undigited(Defs.offset(zone)),
          passed(more, Defs.offset(zone), all)) :
        {Form.zone(_) == True{} : Bool}
      %Equal.sym(String, Form.undigited(Defs.offset(zone)), Defs.offset(zone), offset_stops(zone, ok)) :
        {Form.zone(_) == True{} : Bool}
      offset_taken(zone, ok)

def Laws.written_taken(stamp, fraction, zone, stamped, parted, offsetted):
  match stamp:
    case Defs.Stamp{Chr{+y1}, Chr{+y2}, Chr{+y3}, Chr{+y4}, Chr{+a}, Chr{+m1}, Chr{+m2}, Chr{+b}, Chr{+d1}, Chr{+d2},
      Chr{+t}, Chr{+h1}, Chr{+h2}, Chr{+c}, Chr{+i1}, Chr{+i2}, Chr{+e}, Chr{+s1}, Chr{+s2}}:
      +head = {Bools.left(Bool.and(Bool.and(Bool.and(U32.is_eq(a, 45), U32.is_eq(b, 45)),
        Bool.and(U32.is_eq(c, 58), U32.is_eq(e, 58))),
        Bool.or(U32.is_eq(t, 84), U32.is_eq(t, 116))),
          Bool.and(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
            Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Defs.second(Chr{s1}, Chr{s2})), stamped)
        : {Bool.and(Bool.and(Bool.and(U32.is_eq(a, 45), U32.is_eq(b, 45)),
          Bool.and(U32.is_eq(c, 58), U32.is_eq(e, 58))),
        Bool.or(U32.is_eq(t, 84), U32.is_eq(t, 116))) == True{} : Bool}}
      +tail = {Bools.right(Bool.and(Bool.and(Bool.and(U32.is_eq(a, 45), U32.is_eq(b, 45)),
        Bool.and(U32.is_eq(c, 58), U32.is_eq(e, 58))),
        Bool.or(U32.is_eq(t, 84), U32.is_eq(t, 116))),
          Bool.and(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
            Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Defs.second(Chr{s1}, Chr{s2})), stamped)
        : {Bool.and(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
          Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Defs.second(Chr{s1}, Chr{s2})) == True{} : Bool}}
      +moment = {Bools.left(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
        Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Defs.second(Chr{s1}, Chr{s2}),
        tail) : {Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
        Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})) == True{} : Bool}}
      +sec = {Bools.right(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
        Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Defs.second(Chr{s1}, Chr{s2}),
        tail) : {Defs.second(Chr{s1}, Chr{s2}) == True{} : Bool}}
      Bools.both(Bool.and(Bool.and(Bool.and(U32.is_eq(a, 45), U32.is_eq(b, 45)),
        Bool.and(U32.is_eq(c, 58), U32.is_eq(e, 58))),
        Bool.or(U32.is_eq(t, 84), U32.is_eq(t, 116))),
        Bool.and(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
          Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Bool.and(Defs.second(Chr{s1}, Chr{s2}),
          Form.ending(Defs.after(fraction, zone)))), head,
        Bools.both(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
          Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Bool.and(Defs.second(Chr{s1}, Chr{s2}),
          Form.ending(Defs.after(fraction, zone))), moment,
          Bools.both(Defs.second(Chr{s1}, Chr{s2}), Form.ending(Defs.after(fraction, zone)), sec,
            after_taken(fraction, zone, parted, offsetted))))

# --- what is taken, taken apart ---

# the digits a text starts with
def split.at(
  +x: U32,
  +more: String,
  digit: Bool,
  e: {U32.is_lt(U32.sub(x, 48), 10) == digit : Bool},
  rest: &ds: String -> {Defs.digits(ds) == True{} : Bool} & {more == String.append(ds, Form.undigited(more)) : String}
) -> &ds: String -> {Defs.digits(ds) == True{} : Bool} &
    {SCon{Chr{x}, more} == String.append(ds, Form.undigited.on(digit, SCon{Chr{x}, more}, _u => Form.undigited(more)))
      : String}:
  match digit:
    case True{}:
      (ds, (all, same)) = rest
      (SCon{Chr{x}, ds}, (
        Bools.both(U32.is_lt(U32.sub(x, 48), 10), Defs.digits(ds), e, all),
        Equal.cong(String, String, t => SCon{Chr{x}, t}, more, String.append(ds, Form.undigited(more)), same)))
    case False{}:
      (SNil{}, ({==}, {==}))

def split(
  text: String
) -> &ds: String -> {Defs.digits(ds) == True{} : Bool} & {text == String.append(ds, Form.undigited(text)) : String}:
  match text:
    case SNil{}:
      (SNil{}, ({==}, {==}))
    case SCon{Chr{+x}, +more}:
      split.at(x, more, U32.is_lt(U32.sub(x, 48), 10), {==}, split(more))

# an offset that was taken
def Zoned(text: String) -> Type:
  &zone: Defs.Offset -> {text == Defs.offset(zone) : String} & {Defs.offsetted(zone) == True{} : Bool}

def zone_sound(text: String, taken: {Form.zone(text) == True{} : Bool}) -> Zoned(text):
  match text:
    case SNil{}:
      Empty.absurd(Zoned(SNil{}), Bools.impossible(taken))
    case SCon{Chr{x}, SNil{}}:
      (Defs.Utc{Chr{x}}, ({==}, taken))
    case SCon{Chr{x0}, SCon{Chr{x1}, SNil{}}}:
      Empty.absurd(Zoned(SCon{Chr{x0}, SCon{Chr{x1}, SNil{}}}), Bools.impossible(taken))
    case SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SNil{}}}}:
      Empty.absurd(Zoned(SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SNil{}}}}), Bools.impossible(taken))
    case SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SNil{}}}}}:
      Empty.absurd(Zoned(SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SNil{}}}}}), Bools.impossible(taken))
    case SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}}}:
      Empty.absurd(Zoned(SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SNil{}}}}}}),
        Bools.impossible(taken))
    case SCon{Chr{sign}, SCon{Chr{h1}, SCon{Chr{h2}, SCon{Chr{colon}, SCon{Chr{m1}, SCon{Chr{m2}, SNil{}}}}}}}:
      (Defs.Offset{Chr{sign}, Chr{h1}, Chr{h2}, Chr{colon}, Chr{m1}, Chr{m2}}, ({==}, taken))
    case SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2}, SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{x5}, SCon{Chr{x6}, more}}}}}}}:
      Empty.absurd(Zoned(SCon{Chr{x0}, SCon{Chr{x1}, SCon{Chr{x2},
        SCon{Chr{x3}, SCon{Chr{x4}, SCon{Chr{x5}, SCon{Chr{x6}, more}}}}}}}), Bools.impossible(taken))

# a fraction and an offset that were taken
def Ended(text: String) -> Type:
  &fraction: Defs.Fraction -> &zone: Defs.Offset -> {text == Defs.after(fraction, zone) : String} &
    {Defs.parted(fraction) == True{} : Bool} & {Defs.offsetted(zone) == True{} : Bool}

def fraction.built(
  +dot: U32,
  +x: U32,
  +more: String,
  +ds: String,
  +point: {U32.is_eq(dot, 46) == True{} : Bool},
  +digit: {U32.is_lt(U32.sub(x, 48), 10) == True{} : Bool},
  all: {Defs.digits(ds) == True{} : Bool},
  same: {more == String.append(ds, Form.undigited(more)) : String},
  found: Zoned(Form.undigited(more))
) -> Ended(SCon{Chr{dot}, SCon{Chr{x}, more}}):
  (zone, (written, ok)) = found
  (Defs.Fraction{Chr{dot}, Chr{x}, ds}, (zone, (
    Equal.cong(String, String, t => SCon{Chr{dot}, SCon{Chr{x}, t}}, more,
      String.append(ds, Defs.offset(zone)),
      Equal.trans(String, more, String.append(ds, Form.undigited(more)), String.append(ds, Defs.offset(zone)), same,
        Equal.cong(String, String, t => String.append(ds, t), Form.undigited(more), Defs.offset(zone), written))),
    (Bools.both(U32.is_eq(dot, 46), Bool.and(U32.is_lt(U32.sub(x, 48), 10), Defs.digits(ds)), point,
      Bools.both(U32.is_lt(U32.sub(x, 48), 10), Defs.digits(ds), digit, all)), ok))))

def fraction.split(
  +dot: U32,
  +x: U32,
  +more: String,
  +point: {U32.is_eq(dot, 46) == True{} : Bool},
  +digit: {U32.is_lt(U32.sub(x, 48), 10) == True{} : Bool},
  found: Zoned(Form.undigited(more)),
  parts: &ds: String -> {Defs.digits(ds) == True{} : Bool} & {more == String.append(ds, Form.undigited(more)) : String}
) -> Ended(SCon{Chr{dot}, SCon{Chr{x}, more}}):
  (ds, (all, same)) = parts
  fraction.built(dot, x, more, ds, point, digit, all, same, found)

def fraction_sound(
  +dot: U32,
  text: String,
  +point: {U32.is_eq(dot, 46) == True{} : Bool},
  +taken: {Form.fraction(text) == True{} : Bool}
) -> Ended(SCon{Chr{dot}, text}):
  match text:
    case SNil{}:
      Empty.absurd(Ended(SCon{Chr{dot}, SNil{}}), Bools.impossible(taken))
    case SCon{Chr{+x}, +more}:
      +digit = {Bools.left(U32.is_lt(U32.sub(x, 48), 10), Form.zone(Form.undigited(more)), taken)
        : {U32.is_lt(U32.sub(x, 48), 10) == True{} : Bool}}
      fraction.split(dot, x, more, point, digit,
        zone_sound(Form.undigited(more),
          Bools.right(U32.is_lt(U32.sub(x, 48), 10), Form.zone(Form.undigited(more)), taken)),
        split(more))

# an offset after no fraction
def ending.plain(text: String, found: Zoned(text)) -> Ended(text):
  (zone, (written, ok)) = found
  (Defs.NoFraction{}, (zone, (written, ({==}, ok))))

def ending.at(
  +x: U32,
  +more: String,
  point: Bool,
  e: {U32.is_eq(x, 46) == point : Bool},
  taken: {Form.ending.on(point, Chr{x}, more) == True{} : Bool}
) -> Ended(SCon{Chr{x}, more}):
  match point:
    case True{}:
      fraction_sound(x, more, e, taken)
    case False{}:
      ending.plain(SCon{Chr{x}, more}, zone_sound(SCon{Chr{x}, more}, taken))

def ending_sound(text: String, taken: {Form.ending(text) == True{} : Bool}) -> Ended(text):
  match text:
    case SNil{}:
      Empty.absurd(Ended(SNil{}), Bools.impossible(taken))
    case SCon{Chr{+x}, +more}:
      ending.at(x, more, U32.is_eq(x, 46), {==}, taken)

# the text is the stamp's writing with whatever its rest writes
def Writes(stamp: Defs.Stamp, rest: String, text: String) -> Type:
  @fraction: Defs.Fraction -> @zone: Defs.Offset -> {rest == Defs.after(fraction, zone) : String} ->
    {text == Defs.written(stamp, fraction, zone) : String}

# a stamp that was taken, before what was taken after it
def stamp.built(
  +stamp: Defs.Stamp,
  +rest: String,
  +text: String,
  found: Ended(rest),
  +stamped: {Defs.stamped(stamp) == True{} : Bool},
  same: Writes(stamp, rest, text)
) -> Defs.Written(text):
  (+fraction, (+zone, (written, (parted, offsetted)))) = found
  (stamp, (fraction, (zone, (same(fraction)(zone)(written), (stamped, (parted, offsetted))))))

def Laws.taken_written(text, taken):
  match text:
    case SNil{}:
      Empty.absurd(Defs.Written(SNil{}), Bools.impossible(taken))
    case SCon{Chr{y1}, SNil{}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SNil{}}), Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SNil{}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2}, SNil{}}}), Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SNil{}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SNil{}}}}), Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4}, SNil{}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4}, SNil{}}}}}),
        Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SNil{}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SNil{}}}}}}),
        Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1}, SNil{}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1}, SNil{}}}}}}}), Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SNil{}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SNil{}}}}}}}}), Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
      SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b}, SNil{}}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b}, SNil{}}}}}}}}}),
        Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
      SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SNil{}}}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1},
        SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SNil{}}}}}}}}}}), Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
      SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SCon{Chr{d2}, SNil{}}}}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1},
        SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SCon{Chr{d2}, SNil{}}}}}}}}}}}), Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
      SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SNil{}}}}}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1},
        SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SNil{}}}}}}}}}}}}), Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
      SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b},
      SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SCon{Chr{h1}, SNil{}}}}}}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1},
        SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SCon{Chr{h1}, SNil{}}}}}}}}}}}}}),
        Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
      SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b},
      SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SCon{Chr{h1}, SCon{Chr{h2}, SNil{}}}}}}}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1},
        SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SCon{Chr{d2},
        SCon{Chr{t}, SCon{Chr{h1}, SCon{Chr{h2}, SNil{}}}}}}}}}}}}}}), Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
      SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b},
      SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SCon{Chr{h1}, SCon{Chr{h2}, SCon{Chr{c}, SNil{}}}}}}}}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1},
        SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SCon{Chr{d2},
        SCon{Chr{t}, SCon{Chr{h1}, SCon{Chr{h2}, SCon{Chr{c}, SNil{}}}}}}}}}}}}}}}), Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
      SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b},
      SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SCon{Chr{h1},
      SCon{Chr{h2}, SCon{Chr{c}, SCon{Chr{i1}, SNil{}}}}}}}}}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1},
        SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SCon{Chr{d2},
        SCon{Chr{t}, SCon{Chr{h1}, SCon{Chr{h2}, SCon{Chr{c}, SCon{Chr{i1}, SNil{}}}}}}}}}}}}}}}}),
        Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
      SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b},
      SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SCon{Chr{h1},
      SCon{Chr{h2}, SCon{Chr{c}, SCon{Chr{i1}, SCon{Chr{i2}, SNil{}}}}}}}}}}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1},
        SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SCon{Chr{d2},
        SCon{Chr{t}, SCon{Chr{h1}, SCon{Chr{h2}, SCon{Chr{c}, SCon{Chr{i1}, SCon{Chr{i2}, SNil{}}}}}}}}}}}}}}}}}),
        Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
      SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b},
      SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SCon{Chr{h1},
      SCon{Chr{h2}, SCon{Chr{c}, SCon{Chr{i1}, SCon{Chr{i2}, SCon{Chr{e}, SNil{}}}}}}}}}}}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1},
        SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SCon{Chr{d2},
        SCon{Chr{t}, SCon{Chr{h1}, SCon{Chr{h2}, SCon{Chr{c},
        SCon{Chr{i1}, SCon{Chr{i2}, SCon{Chr{e}, SNil{}}}}}}}}}}}}}}}}}}), Bools.impossible(taken))
    case SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
      SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b},
      SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SCon{Chr{h1},
      SCon{Chr{h2}, SCon{Chr{c}, SCon{Chr{i1}, SCon{Chr{i2}, SCon{Chr{e}, SCon{Chr{s1}, SNil{}}}}}}}}}}}}}}}}}}}:
      Empty.absurd(Defs.Written(SCon{Chr{y1}, SCon{Chr{y2},
        SCon{Chr{y3}, SCon{Chr{y4}, SCon{Chr{a}, SCon{Chr{m1},
        SCon{Chr{m2}, SCon{Chr{b}, SCon{Chr{d1}, SCon{Chr{d2},
        SCon{Chr{t}, SCon{Chr{h1}, SCon{Chr{h2}, SCon{Chr{c},
        SCon{Chr{i1}, SCon{Chr{i2}, SCon{Chr{e}, SCon{Chr{s1}, SNil{}}}}}}}}}}}}}}}}}}}), Bools.impossible(taken))
    case SCon{Chr{+y1}, SCon{Chr{+y2}, SCon{Chr{+y3}, SCon{Chr{+y4},
      SCon{Chr{+a}, SCon{Chr{+m1}, SCon{Chr{+m2}, SCon{Chr{+b},
      SCon{Chr{+d1}, SCon{Chr{+d2}, SCon{Chr{+t}, SCon{Chr{+h1},
      SCon{Chr{+h2}, SCon{Chr{+c}, SCon{Chr{+i1}, SCon{Chr{+i2},
      SCon{Chr{+e}, SCon{Chr{+s1}, SCon{Chr{+s2}, +rest}}}}}}}}}}}}}}}}}}}:
      +head = {Bools.left(Bool.and(Bool.and(Bool.and(U32.is_eq(a, 45), U32.is_eq(b, 45)),
        Bool.and(U32.is_eq(c, 58), U32.is_eq(e, 58))),
        Bool.or(U32.is_eq(t, 84), U32.is_eq(t, 116))),
          Bool.and(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
            Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})),
            Bool.and(Defs.second(Chr{s1}, Chr{s2}), Form.ending(rest))), taken)
        : {Bool.and(Bool.and(Bool.and(U32.is_eq(a, 45), U32.is_eq(b, 45)),
          Bool.and(U32.is_eq(c, 58), U32.is_eq(e, 58))),
        Bool.or(U32.is_eq(t, 84), U32.is_eq(t, 116))) == True{} : Bool}}
      +tail = {Bools.right(Bool.and(Bool.and(Bool.and(U32.is_eq(a, 45), U32.is_eq(b, 45)),
        Bool.and(U32.is_eq(c, 58), U32.is_eq(e, 58))),
        Bool.or(U32.is_eq(t, 84), U32.is_eq(t, 116))),
          Bool.and(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
            Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})),
            Bool.and(Defs.second(Chr{s1}, Chr{s2}), Form.ending(rest))), taken)
        : {Bool.and(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
          Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Bool.and(Defs.second(Chr{s1}, Chr{s2}), Form.ending(rest)))
          == True{} : Bool}}
      +moment = {Bools.left(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
        Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Bool.and(Defs.second(Chr{s1}, Chr{s2}), Form.ending(rest)),
        tail) : {Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
        Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})) == True{} : Bool}}
      +last = {Bools.right(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
        Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Bool.and(Defs.second(Chr{s1}, Chr{s2}), Form.ending(rest)),
        tail) : {Bool.and(Defs.second(Chr{s1}, Chr{s2}), Form.ending(rest)) == True{} : Bool}}
      +sec = {Bools.left(Defs.second(Chr{s1}, Chr{s2}), Form.ending(rest),
        last) : {Defs.second(Chr{s1}, Chr{s2}) == True{} : Bool}}
      stamp.built(Defs.Stamp{Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{a}, Chr{m1}, Chr{m2}, Chr{b}, Chr{d1}, Chr{d2},
        Chr{t}, Chr{h1}, Chr{h2}, Chr{c}, Chr{i1}, Chr{i2}, Chr{e}, Chr{s1}, Chr{s2}}, rest,
        SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
        SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b},
        SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SCon{Chr{h1},
        SCon{Chr{h2}, SCon{Chr{c}, SCon{Chr{i1}, SCon{Chr{i2},
        SCon{Chr{e}, SCon{Chr{s1}, SCon{Chr{s2}, rest}}}}}}}}}}}}}}}}}}},
        ending_sound(rest, Bools.right(Defs.second(Chr{s1}, Chr{s2}), Form.ending(rest), last)),
        Bools.both(Bool.and(Bool.and(Bool.and(U32.is_eq(a, 45), U32.is_eq(b, 45)),
          Bool.and(U32.is_eq(c, 58), U32.is_eq(e, 58))),
        Bool.or(U32.is_eq(t, 84), U32.is_eq(t, 116))),
          Bool.and(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
            Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Defs.second(Chr{s1}, Chr{s2})), head,
            Bools.both(Bool.and(Defs.date(Chr{y1}, Chr{y2}, Chr{y3}, Chr{y4}, Chr{m1}, Chr{m2}, Chr{d1}, Chr{d2}),
            Defs.clock(Chr{h1}, Chr{h2}, Chr{i1}, Chr{i2})), Defs.second(Chr{s1}, Chr{s2}), moment, sec)),
        fraction => zone => written => Equal.cong(String, String,
          tl => SCon{Chr{y1}, SCon{Chr{y2}, SCon{Chr{y3}, SCon{Chr{y4},
          SCon{Chr{a}, SCon{Chr{m1}, SCon{Chr{m2}, SCon{Chr{b},
          SCon{Chr{d1}, SCon{Chr{d2}, SCon{Chr{t}, SCon{Chr{h1},
          SCon{Chr{h2}, SCon{Chr{c}, SCon{Chr{i1}, SCon{Chr{i2},
          SCon{Chr{e}, SCon{Chr{s1}, SCon{Chr{s2}, tl}}}}}}}}}}}}}}}}}}}, rest, Defs.after(fraction, zone),
          written))
