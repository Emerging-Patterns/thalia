# proofs of laws/TextsAreCutWhole.bend
import Base
import 0x79cd39890be47efdf555c25c8fdbfe55/src/facts/bools.bend as Bools
import 0x79cd39890be47efdf555c25c8fdbfe55/src/facts/text.bend as Lemmas
import ../src/text.bend as Text
import ../laws/defs/Texts.bend as Texts
import ../laws/TextsAreCutWhole.bend as Laws

# appending goes from the left or from the right
law append_assoc:
  for +one: String
  for +two: String
  for +three: String
  {String.append(String.append(one, two), three)
    == String.append(one, String.append(two, three)) : String}

def append_assoc(one, two, three):
  match one:
    case SNil{}:
      {==}
    case SCon{+char, +more}:
      Equal.cong(String, String, rest => SCon{char, rest},
        String.append(String.append(more, two), three),
        String.append(more, String.append(two, three)),
        append_assoc(more, two, three))

# whether the character at the colon's place is one
def colon(place: Text.Place, char: Char) -> Bool:
  match place:
    case Text.Colon{}:
      Char.is_eq(char, ':')
    case _:
      True{}

law entered_colon:
  for +char: Char
  for quote: Bool
  for is_colon: Bool
  for opens: Bool
  for ee: {Char.is_eq(char, ':') == is_colon : Bool}
  {colon(Text.entered(quote, Bool.and(is_colon, opens)), char) == True{} : Bool}

def entered_colon(char, quote, is_colon, opens, ee):
  match quote is_colon opens:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      ee
    case False{} True{} False{}:
      {==}
    case False{} False{} _:
      {==}

law picked_colon:
  for +char: Char
  for +opens: Bool
  for goes: Bool
  {colon(Bool.pick(Text.Place, goes, Text.Named{}, Text.enter(char, opens)),
    char) == True{} : Bool}

def picked_colon(char, opens, goes):
  match goes:
    case True{}:
      {==}
    case False{}:
      entered_colon(char, Char.is_eq(char, '\''), Char.is_eq(char, ':'), opens,
        {==})

law quoted_colon:
  for +char: Char
  for quote: Bool
  {colon(Bool.pick(Text.Place, quote, Text.Plain{}, Text.Quoted{}), char)
    == True{} : Bool}

def quoted_colon(char, quote):
  match quote:
    case True{}:
      {==}
    case False{}:
      {==}

# only a colon is at the colon's place
law step_colon:
  for before: Text.Place
  for +char: Char
  for +opens: Bool
  {colon(Text.step(before, char, opens), char) == True{} : Bool}

def step_colon(before, char, opens):
  match before:
    case Text.Plain{}:
      entered_colon(char, Char.is_eq(char, '\''), Char.is_eq(char, ':'), opens,
        {==})
    case Text.Quoted{}:
      quoted_colon(char, Char.is_eq(char, '\''))
    case Text.Colon{}:
      picked_colon(char, opens, Text.goes_on(char))
    case Text.Named{}:
      picked_colon(char, opens, Text.goes_on(char))

# a character that is put in front is in front
law put_joined:
  for place: Text.Place
  for +char: Char
  for +cut: Text.Cut
  for +ok: {colon(place, char) == True{} : Bool}
  {Texts.joined(Text.put(place, char, cut)) == SCon{char, Texts.joined(cut)}
    : String}

def put_joined(place, char, cut, ok):
  match place cut:
    case Text.Named{} Text.Cut{_, _, _}:
      {==}
    case Text.Colon{} Text.Cut{+name, +after, +slots}:
      Equal.cong(Char, String,
        xx => SCon{xx, Texts.joined(Text.Cut{name, after, slots})}, ':', char,
        Equal.sym(Char, char, ':', Lemmas.char_equal(char, ':', ok)))
    case Text.Plain{} Text.Cut{+name, +after, +slots}:
      Equal.cong(String, String, xx => SCon{char, xx},
        String.append(String.append(name, after), Texts.slots.joined(slots)),
        String.append(name, String.append(after, Texts.slots.joined(slots))),
        append_assoc(name, after, Texts.slots.joined(slots)))
    case Text.Quoted{} Text.Cut{+name, +after, +slots}:
      Equal.cong(String, String, xx => SCon{char, xx},
        String.append(String.append(name, after), Texts.slots.joined(slots)),
        String.append(name, String.append(after, Texts.slots.joined(slots))),
        append_assoc(name, after, Texts.slots.joined(slots)))

# from any place on
law cut_from:
  for +txt: String
  for +before: Text.Place
  {Texts.joined(Text.cut.on(txt, before)) == txt : String}

def cut_from(txt, before):
  match txt:
    case SNil{}:
      {==}
    case SCon{+char, +rest}:
      +place = Text.step(before, char, Text.opens(rest))
      Equal.trans(String,
        Texts.joined(Text.put(place, char, Text.cut.on(rest, place))),
        SCon{char, Texts.joined(Text.cut.on(rest, place))}, SCon{char, rest},
        put_joined(place, char, Text.cut.on(rest, place),
          step_colon(before, char, Text.opens(rest))),
        Equal.cong(String, String, xx => SCon{char, xx},
          Texts.joined(Text.cut.on(rest, place)), rest, cut_from(rest, place)))

def Laws.cut_whole(txt):
  cut_from(txt, Text.Plain{})

# no name is left open by a character outside of one
def unnamed(place: Text.Place) -> Bool:
  match place:
    case Text.Named{}:
      False{}
    case _:
      True{}

law put_unnamed:
  for place: Text.Place
  for char: Char
  for cut: Text.Cut
  for ok: {unnamed(place) == True{} : Bool}
  {Laws.name(Text.put(place, char, cut)) == "" : String}

def put_unnamed(place, char, cut, ok):
  match place cut:
    case Text.Named{} Text.Cut{_, _, _}:
      Empty.absurd({Laws.name(Text.put(Text.Named{}, char, cut)) == "" : String},
        Bools.impossible(ok))
    case Text.Colon{} Text.Cut{_, _, _}:
      {==}
    case Text.Plain{} Text.Cut{_, _, _}:
      {==}
    case Text.Quoted{} Text.Cut{_, _, _}:
      {==}

law entered_unnamed:
  for quote: Bool
  for colon: Bool
  {unnamed(Text.entered(quote, colon)) == True{} : Bool}

def entered_unnamed(quote, colon):
  match quote colon:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def Laws.starts_outside(txt):
  match txt:
    case SNil{}:
      {==}
    case SCon{+char, +rest}:
      +place = Text.enter(char, Text.opens(rest))
      put_unnamed(place, char, Text.cut.on(rest, place),
        entered_unnamed(Char.is_eq(char, '\''),
          Bool.and(Char.is_eq(char, ':'), Text.opens(rest))))
