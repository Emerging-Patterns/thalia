# When two texts are the same.
import Base
import ezjson@1.15.0.0/src/value.bend as Value
import ./bools.bend as Bools

# a bit is itself
law bit_same:
  for bb: Bool
  {Word.cmp.fin(bb, bb, EQ{}) == EQ{} : Cmp}

# by the cases of bb
def bit_same(bb):
  match bb:
    case True{}:
      {==}
    case False{}:
      {==}

# a word is itself
law word_same:
  for +nn: Nat
  for +ww: Word(nn)
  {Word.cmp(nn, ww, ww) == EQ{} : Cmp}

# by induction on nn and ww
def word_same(nn, ww):
  match nn ww:
    case 0n WNil{}:
      {==}
    case 1n+(+pp) WCon{+bb, +tt}:
      %Equal.sym(Cmp, Word.cmp(pp, tt, tt), EQ{}, word_same(pp, tt)) :
        {Word.cmp.fin(bb, bb, _) == EQ{} : Cmp}
      bit_same(bb)

# a character is itself
law char_same:
  for +cc: Char
  {Char.is_eq(cc, cc) == True{} : Bool}

# by the cases of cc, with word_same
def char_same(cc):
  match cc:
    case Chr{U32{+ww}}:
      Equal.cong(Cmp, Bool, xx => Cmp.is_eq(xx), Word.cmp(32n, ww, ww), EQ{},
        word_same(32n, ww))

# a text is itself
law text_same:
  for +txt: String
  {String.eq(txt, txt) == True{} : Bool}

# by induction on txt
def text_same(txt):
  match txt:
    case SNil{}:
      {==}
    case SCon{+cc, +tt}:
      %Equal.sym(Bool, Char.is_eq(cc, cc), True{}, char_same(cc)) :
        {String.eq.go(tt, tt, _) == True{} : Bool}
      text_same(tt)

# what follows for words of the same bits after the first (from bolt)
law word_equal.at:
  for -pp: Nat
  for -at: Word(pp)
  for -bt: Word(pp)
  for cc: Cmp
  for +ec: {Word.cmp(pp, at, bt) == cc : Cmp}
  for ih: {Cmp.is_eq(Word.cmp(pp, at, bt)) == True{} : Bool}
    -> {at == bt : Word(pp)}
  for ab: Bool
  for bb: Bool
  for ee: {Cmp.is_eq(Word.cmp.fin(ab, bb, cc)) == True{} : Bool}
  {WCon{ab, at} == WCon{bb, bt} : Word.Con<pp>}

def word_equal.at(pp, at, bt, cc, ec, ih, ab, bb, ee):
  match cc:
    case LT{}:
      Empty.absurd({WCon{ab, at} == WCon{bb, bt} : Word.Con<pp>},
        Bools.impossible(ee))
    case GT{}:
      Empty.absurd({WCon{ab, at} == WCon{bb, bt} : Word.Con<pp>},
        Bools.impossible(ee))
    case EQ{}:
      match ab bb:
        case False{} False{}:
          Equal.cong(Word(pp), Word.Con<pp>, ww => WCon{False{}, ww}, at, bt,
            ih(Equal.cong(Cmp, Bool, xx => Cmp.is_eq(xx), Word.cmp(pp, at, bt),
              EQ{}, ec)))
        case True{} True{}:
          Equal.cong(Word(pp), Word.Con<pp>, ww => WCon{True{}, ww}, at, bt,
            ih(Equal.cong(Cmp, Bool, xx => Cmp.is_eq(xx), Word.cmp(pp, at, bt),
              EQ{}, ec)))
        case False{} True{}:
          Empty.absurd({WCon{False{}, at} == WCon{True{}, bt} : Word.Con<pp>},
            Bools.impossible(ee))
        case True{} False{}:
          Empty.absurd({WCon{True{}, at} == WCon{False{}, bt} : Word.Con<pp>},
            Bools.impossible(ee))

# words that compare the same are
law word_equal:
  for +nn: Nat
  for +aw: Word(nn)
  for +bw: Word(nn)
  for +ee: {Cmp.is_eq(Word.cmp(nn, aw, bw)) == True{} : Bool}
  {aw == bw : Word(nn)}

# by induction on nn, aw and bw
def word_equal(nn, aw, bw, ee):
  match nn aw bw:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+pp) WCon{ab, +at} WCon{bb, +bt}:
      word_equal.at(pp, at, bt, Word.cmp(pp, at, bt), {==},
        xx => word_equal(pp, at, bt, xx), ab, bb, ee)

# numbers that compare the same are
law number_equal:
  for +aa: U32
  for +bb: U32
  for +ee: {U32.is_eq(aa, bb) == True{} : Bool}
  {aa == bb : U32}

# by the cases of aa and bb, with word_equal
def number_equal(aa, bb, ee):
  match aa bb:
    case U32{+aw} U32{+bw}:
      Equal.cong(Word(32n), U32, ww => U32{ww}, aw, bw,
        word_equal(32n, aw, bw, ee))

# characters that compare the same are
law char_equal:
  for +aa: Char
  for +bb: Char
  for +ee: {Char.is_eq(aa, bb) == True{} : Bool}
  {aa == bb : Char}

# by the cases of aa and bb, with word_equal
def char_equal(aa, bb, ee):
  match aa bb:
    case Chr{U32{+aw}} Chr{U32{+bw}}:
      Equal.cong(Word(32n), Char, ww => Chr{U32{ww}}, aw, bw,
        word_equal(32n, aw, bw, ee))

# texts that compare the same are, once it is named what their first
# characters do
law text_equal.at:
  for +ac: Char
  for +at: String
  for +bc: Char
  for +bt: String
  for +same: Bool
  for +es: {Char.is_eq(ac, bc) == same : Bool}
  for ih: {String.eq(at, bt) == True{} : Bool} -> {at == bt : String}
  for +ee: {String.eq.go(at, bt, same) == True{} : Bool}
  {SCon{ac, at} == SCon{bc, bt} : String}

def text_equal.at(ac, at, bc, bt, same, es, ih, ee):
  match same:
    case False{}:
      Empty.absurd({SCon{ac, at} == SCon{bc, bt} : String}, Bools.impossible(ee))
    case True{}:
      Equal.trans(String, SCon{ac, at}, SCon{bc, at}, SCon{bc, bt},
        Equal.cong(Char, String, xx => SCon{xx, at}, ac, bc,
          char_equal(ac, bc, es)),
        Equal.cong(String, String, xx => SCon{bc, xx}, at, bt, ih(ee)))

# texts that compare the same are
law text_equal:
  for +aa: String
  for +bb: String
  for +ee: {String.eq(aa, bb) == True{} : Bool}
  {aa == bb : String}

# by induction on aa and bb
def text_equal(aa, bb, ee):
  match aa bb:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{bc, bt}:
      Empty.absurd({SNil{} == SCon{bc, bt} : String}, Bools.impossible(ee))
    case SCon{ac, at} SNil{}:
      Empty.absurd({SCon{ac, at} == SNil{} : String}, Bools.impossible(ee))
    case SCon{+ac, +at} SCon{+bc, +bt}:
      text_equal.at(ac, at, bc, bt, Char.is_eq(ac, bc), {==},
        xx => text_equal(at, bt, xx), ee)

# ezjson, which stops at the first difference, compares the same way
law find_miss:
  for +aa: String
  for +bb: String
  {Value.find.eq.go(aa, bb, False{}) == False{} : Bool}

# by the cases of aa and bb
def find_miss(aa, bb):
  match aa bb:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_, _}:
      {==}
    case SCon{_, _} SNil{}:
      {==}
    case SCon{_, _} SCon{_, _}:
      {==}

# as String.eq, after characters that were the same or not
law find_as_text.at:
  for +at: String
  for +bt: String
  for +same: Bool
  for ih: {Value.find.eq(at, bt) == String.eq(at, bt) : Bool}
  {Value.find.eq.go(at, bt, same) == String.eq.go(at, bt, same) : Bool}

def find_as_text.at(at, bt, same, ih):
  match same:
    case True{}:
      ih
    case False{}:
      find_miss(at, bt)

# as String.eq
law find_as_text:
  for +aa: String
  for +bb: String
  {Value.find.eq(aa, bb) == String.eq(aa, bb) : Bool}

# by induction on aa and bb
def find_as_text(aa, bb):
  match aa bb:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_, _}:
      {==}
    case SCon{_, _} SNil{}:
      {==}
    case SCon{+ac, +at} SCon{+bc, +bt}:
      find_as_text.at(at, bt, Char.is_eq(ac, bc), find_as_text(at, bt))

# two texts differ either way round, once it is named whether they do
law differ_back.at:
  for +aa: String
  for +bb: String
  for +back: Bool
  for +eb: {String.eq(bb, aa) == back : Bool}
  for +hh: {String.eq(aa, bb) == False{} : Bool}
  {back == False{} : Bool}

def differ_back.at(aa, bb, back, eb, hh):
  match back:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, String.eq(aa, bb), False{},
        Equal.trans(Bool, True{}, String.eq(aa, aa), String.eq(aa, bb),
          Equal.sym(Bool, String.eq(aa, aa), True{}, text_same(aa)),
          Equal.cong(String, Bool, xx => String.eq(aa, xx), aa, bb,
            Equal.sym(String, bb, aa, text_equal(bb, aa, eb)))), hh)

# two texts differ either way round
law differ_back:
  for +aa: String
  for +bb: String
  for +hh: {String.eq(aa, bb) == False{} : Bool}
  {String.eq(bb, aa) == False{} : Bool}

# from differ_back.at
def differ_back(aa, bb, hh):
  differ_back.at(aa, bb, String.eq(bb, aa), {==}, hh)

# one text is another as that one is it, once it is named whether they are
law same_back.at:
  for +aa: String
  for +bb: String
  for +one: Bool
  for +two: Bool
  for +e1: {String.eq(aa, bb) == one : Bool}
  for +e2: {String.eq(bb, aa) == two : Bool}
  {one == two : Bool}

def same_back.at(aa, bb, one, two, e1, e2):
  match one two:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case False{} two:
      Equal.sym(Bool, two, False{}, Equal.trans(Bool, two, String.eq(bb, aa),
        False{}, Equal.sym(Bool, String.eq(bb, aa), two, e2),
        differ_back(aa, bb, e1)))
    case one False{}:
      Equal.trans(Bool, one, String.eq(aa, bb), False{},
        Equal.sym(Bool, String.eq(aa, bb), one, e1),
        differ_back(bb, aa, e2))

# one text is another as that one is it
law same_back:
  for +aa: String
  for +bb: String
  {String.eq(aa, bb) == String.eq(bb, aa) : Bool}

# from same_back.at
def same_back(aa, bb):
  same_back.at(aa, bb, String.eq(aa, bb), String.eq(bb, aa), {==}, {==})
