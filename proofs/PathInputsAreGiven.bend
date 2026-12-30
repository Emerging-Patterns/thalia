# proofs of laws/PathInputsAreGiven.bend
import Base
import ezhttp@0.36.0.0/src/qs.bend as Qs
import ../laws/PathInputsAreGiven.bend as Laws
import ../laws/defs/Texts.bend as Texts
import ../src/input.bend as I
import ../src/declared.bend as Declared
import ../src/route.bend as R
import ./lemmas/Bools.bend as Bools
import ./lemmas/Declared.bend as Sound
import ./lemmas/Text.bend as Text
import ./lemmas/Writes.bend as Writes

# whether there is a text exactly when there should be, and never an empty one
def there(value: Maybe<&2, String>, wanted: Bool) -> Bool:
  match value wanted:
    case None{} False{}:
      True{}
    case Some{value} True{}:
      Bool.not(String.is_empty(value))
    case _ _:
      False{}

# one that should be there is
law there_some:
  for +value: Maybe<&2, String>
  for +hh: {there(value, True{}) == True{} : Bool}
  {Texts.some_text(value) == True{} : Bool}

def there_some(value, hh):
  match value:
    case None{}:
      Empty.absurd({False{} == True{} : Bool}, Bools.impossible(hh))
    case Some{_}:
      hh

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
        Writes.differ_back(aa, bb, e1)))
    case one False{}:
      Equal.trans(Bool, one, String.eq(aa, bb), False{},
        Equal.sym(Bool, String.eq(aa, bb), one, e1),
        Writes.differ_back(bb, aa, e2))

# one text is another as that one is it
law same_back:
  for +aa: String
  for +bb: String
  {String.eq(aa, bb) == String.eq(bb, aa) : Bool}

def same_back(aa, bb):
  same_back.at(aa, bb, String.eq(aa, bb), String.eq(bb, aa), {==}, {==})

# one more input of the path, with a text that isn't empty
law one_more:
  for +later: Maybe<&2, String>
  for +wanted: Bool
  for +got: String
  for +hit: Bool
  for +full: {Bool.not(String.is_empty(got)) == True{} : Bool}
  for +hh: {there(later, wanted) == True{} : Bool}
  {there(Qs.get.pick(later, got, hit), Bool.or(hit, wanted)) == True{} : Bool}

def one_more(later, wanted, got, hit, full, hh):
  match later wanted hit:
    case None{} False{} True{}:
      full
    case None{} False{} False{}:
      {==}
    case None{} True{} _:
      Empty.absurd({there(Qs.get.pick(None{}, got, hit), Bool.or(hit, True{}))
        == True{} : Bool}, Bools.impossible(hh))
    case Some{+value} True{} True{}:
      hh
    case Some{+value} True{} False{}:
      hh
    case Some{+value} False{} +hit:
      Empty.absurd({there(Some{value}, Bool.or(hit, False{})) == True{} : Bool},
        Bools.impossible(hh))

# whether there are pairs, and they are as they should be for a name
def paired(got: Maybe<&2, List<&2, Qs.Kv()>>, name: String, wanted: Bool)
  -> Bool:
  match got:
    case None{}:
      True{}
    case Some{pairs}:
      there(Qs.get(pairs, name), wanted)

# an input's part and the parts after it
law slot_paired:
  for +key: String
  for +got: String
  for +full: Bool
  for +ee: {Bool.not(String.is_empty(got)) == full : Bool}
  for +rest: Maybe<&2, List<&2, Qs.Kv()>>
  for +name: String
  for +wanted: Bool
  for +hh: {paired(rest, name, wanted) == True{} : Bool}
  {paired(R.both(R.given(full, [(key, got)]), rest), name,
    Bool.or(String.eq(name, key), wanted)) == True{} : Bool}

def slot_paired(key, got, full, ee, rest, name, wanted, hh):
  match full rest:
    case False{} _:
      {==}
    case True{} None{}:
      {==}
    case True{} Some{+pairs}:
      %same_back(key, name) :
        {there(Qs.get.pick(Qs.get(pairs, name), got, String.eq(key, name)),
          Bool.or(_, wanted)) == True{} : Bool}
      one_more(Qs.get(pairs, name), wanted, got, String.eq(key, name), ee, hh)

# a part of the same text and the parts after it
law text_paired:
  for +same: Bool
  for +rest: Maybe<&2, List<&2, Qs.Kv()>>
  for +name: String
  for +wanted: Bool
  for +hh: {paired(rest, name, wanted) == True{} : Bool}
  {paired(R.both(R.given(same, Nil{}), rest), name, wanted) == True{} : Bool}

def text_paired(same, rest, name, wanted, hh):
  match same rest:
    case False{} _:
      {==}
    case True{} None{}:
      {==}
    case True{} Some{_}:
      hh

# either part
law part_paired:
  for +slot: Bool
  for +want: String
  for +got: String
  for +names: List<&2, String>
  for +rest: Maybe<&2, List<&2, Qs.Kv()>>
  for +name: String
  for +hh: {paired(rest, name, Declared.has(name, names)) == True{} : Bool}
  {paired(R.both(R.part(slot, want, got), rest), name, Declared.has(name,
    I.with(String, slot, Declared.slot(want), names))) == True{} : Bool}

def part_paired(slot, want, got, names, rest, name, hh):
  match slot:
    case True{}:
      slot_paired(Declared.slot(want), got, Bool.not(String.is_empty(got)),
        {==}, rest, name, Declared.has(name, names), hh)
    case False{}:
      text_paired(String.eq(want, got), rest, name, Declared.has(name, names),
        hh)

# all parts: there is a text for exactly the names in the route's path
law all_paired:
  for +route: List<&2, String>
  for +parts: List<&2, String>
  for +name: String
  {paired(R.slots(route, parts), name, Declared.has(name, Declared.slots(route)))
    == True{} : Bool}

def all_paired(route, parts, name):
  match route parts:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+want, +route} Con{+got, +parts}:
      part_paired(Declared.is_slot(want), want, got, Declared.slots(route),
        R.slots(route, parts), name, all_paired(route, parts, name))

# as `within_has`, once it is named whether the first is the one
law within_one:
  for +same: Bool
  for +name: String
  for +other: String
  for +more: List<&2, String>
  for +all: List<&2, String>
  for +ee: {String.eq(name, other) == same : Bool}
  for +within: {Bool.and(Declared.has(other, all), Declared.within(more, all))
    == True{} : Bool}
  for +has: {Bool.or(same, Declared.has(name, more)) == True{} : Bool}
  for ih: @+hh: {Declared.has(name, more) == True{} : Bool}
    -> {Declared.has(name, all) == True{} : Bool}
  {Declared.has(name, all) == True{} : Bool}

def within_one(same, name, other, more, all, ee, within, has, ih):
  match same:
    case True{}:
      %Equal.sym(String, name, other, Text.text_equal(name, other, ee)) :
        {Declared.has(_, all) == True{} : Bool}
      Bools.left(Declared.has(other, all), Declared.within(more, all), within)
    case False{}:
      ih(has)

# what is among some is among all
law within_has:
  for +some: List<&2, String>
  for +all: List<&2, String>
  for +name: String
  for +within: {Declared.within(some, all) == True{} : Bool}
  for +has: {Declared.has(name, some) == True{} : Bool}
  {Declared.has(name, all) == True{} : Bool}

def within_has(some, all, name, within, has):
  match some:
    case Nil{}:
      Empty.absurd({Declared.has(name, all) == True{} : Bool},
        Bools.impossible(has))
    case Con{+other, +more}:
      within_one(String.eq(name, other), name, other, more, all, {==}, within,
        has, hh => within_has(more, all, name,
          Bools.right(Declared.has(other, all), Declared.within(more, all),
            within), hh))

# what is so of the same pairs and the same wish
law either:
  for +one: Maybe<&2, List<&2, Qs.Kv()>>
  for +two: Maybe<&2, List<&2, Qs.Kv()>>
  for +name: String
  for +wanted: Bool
  for +wish: Bool
  for +e1: {one == two : Maybe<&2, List<&2, Qs.Kv()>>}
  for +e2: {wanted == wish : Bool}
  {paired(two, name, wish) == paired(one, name, wanted) : Bool}

def either(one, two, name, wanted, wish, e1, e2):
  %e1 : {paired(_, name, wish) == paired(one, name, wanted) : Bool}
  %e2 : {paired(one, name, _) == paired(one, name, wanted) : Bool}
  {==}

def Laws.path_given(path, inputs, answer, parts, pairs, name, sound, found,
  input):
  +route = {String.split(path, '/') : List<&2, String>}
  +inside = within_has(I.names(I.Path{}, inputs), Declared.slots(route), name,
    Sound.slots_there(path, inputs, answer, sound), input)
  there_some(Qs.get(pairs, name), Equal.trans(Bool,
    there(Qs.get(pairs, name), True{}),
    paired(R.slots(route, parts), name,
      Declared.has(name, Declared.slots(route))), True{},
    either(R.slots(route, parts), Some{pairs}, name,
      Declared.has(name, Declared.slots(route)), True{}, found, inside),
    all_paired(route, parts, name)))
