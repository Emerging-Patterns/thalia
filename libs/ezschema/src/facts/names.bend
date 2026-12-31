# The set of names (names.bend) holds what was added to it: `add` answers
# whether the name was there, and the set it gives has that name and those it
# had. `has` says what is in a set; nothing runs it.
import Base
import ../names.bend as Names
import ./bools.bend as Bools
import ./text.bend as Text

# --- what a set holds ---

# whether a name ends at this place
def ends(set: Names.Names) -> Bool:  # noqa: L001 only proofs read it
  match set:
    case Names.Rest{rest}:
      match rest:
        case SNil{}:
          True{}
        case SCon{_, _}:
          False{}
    case Names.Node{end, _}:
      end
    case _:
      False{}

# what comes next at this place
def fan(set: Names.Names) -> Names.Names:  # noqa: L001 only proofs read it
  match set:
    case Names.Rest{rest}:
      match rest:
        case SNil{}:
          Names.Tip{}
        case SCon{next, tail}:
          Names.One{next, Names.Rest{tail}}
    case Names.Node{_, next}:
      next
    case _:
      Names.Tip{}

# what is under a key of a fork or a leaf
def look(set: Names.Names, key: List<&2, Bool>) -> Names.Names:  # noqa: L001 only proofs read it
  match set:
    case Names.Leaf{other, under}:
      Bool.pick(Names.Names, Names.same(other, key), under, Names.Tip{})
    case Names.Fork{here, no, yes}:
      match key:
        case Nil{}:
          here
        case Con{True{}, more}:
          look(yes, more)
        case Con{False{}, more}:
          look(no, more)
    case _:
      Names.Tip{}

# the place a character leads to
def get(next: Names.Names, +char: Char) -> Names.Names:  # noqa: L001 only proofs read it
  match next:
    case Names.Tip{}:
      Names.Tip{}
    case Names.One{old, under}:
      Bool.pick(Names.Names, Char.is_eq(old, char), under, Names.Tip{})
    case next:
      look(next, Names.bits(char))

# whether a name is in the set
def has(name: String, set: Names.Names) -> Bool:  # noqa: L001 only proofs read it
  match name:
    case SNil{}:
      ends(set)
    case SCon{char, tail}:
      has(tail, get(fan(set), char))

# --- what `add` makes of a set ---

# two keys that part, as `Names.apart` puts them together
def parted(  # noqa: L001 only proofs read it
  one: List<&2, Bool>,
  +set: Names.Names,
  two: List<&2, Bool>,
  under: Names.Names
) -> Names.Names:
  match one two:
    case Nil{} Nil{}:
      under
    case Nil{} Con{y, ys}:
      Names.side(y, set, Names.Leaf{ys, under}, Names.Tip{})
    case Con{+x, xs} Nil{}:
      +xs = xs
      Names.Fork{under, Bool.pick(Names.Names, x, Names.Tip{}, Names.Leaf{xs, set}),
        Bool.pick(Names.Names, x, Names.Leaf{xs, set}, Names.Tip{})}
    case Con{False{}, xs} Con{False{}, ys}:
      Names.Fork{Names.Tip{}, parted(xs, set, ys, under), Names.Tip{}}
    case Con{True{}, xs} Con{True{}, ys}:
      Names.Fork{Names.Tip{}, Names.Tip{}, parted(xs, set, ys, under)}
    case Con{False{}, xs} Con{True{}, ys}:
      Names.Fork{Names.Tip{}, Names.Leaf{xs, set}, Names.Leaf{ys, under}}
    case Con{True{}, xs} Con{False{}, ys}:
      Names.Fork{Names.Tip{}, Names.Leaf{ys, under}, Names.Leaf{xs, set}}

# a leaf, by whether it is the key's
def leafed(  # noqa: L001 only proofs read it
  hit: Bool,
  +other: List<&2, Bool>,
  set: Names.Names,
  key: List<&2, Bool>,
  under: Names.Names
) -> Names.Names:
  match hit:
    case True{}:
      Names.Leaf{other, under}
    case False{}:
      parted(other, set, key, under)

# a fan with this under a key
def put(set: Names.Names, +key: List<&2, Bool>, under: Names.Names) -> Names.Names:  # noqa: L001 only proofs read it
  match set:
    case Names.Leaf{+other, old}:
      leafed(Names.same(other, key), other, old, key, under)
    case Names.Fork{here, no, yes}:
      match key:
        case Nil{}:
          Names.Fork{under, no, yes}
        case Con{True{}, more}:
          Names.Fork{here, no, put(yes, more, under)}
        case Con{False{}, more}:
          Names.Fork{here, put(no, more, under), yes}
    case _:
      Names.Leaf{key, under}

# the one character there was, by whether it is the one put
def alone(  # noqa: L001 only proofs read it
  hit: Bool,
  +old: Char,
  set: Names.Names,
  char: Char,
  under: Names.Names
) -> Names.Names:
  match hit:
    case True{}:
      Names.One{old, under}
    case False{}:
      parted(Names.bits(old), set, Names.bits(char), under)

# what comes next, with this under a character
def put.one(next: Names.Names, +char: Char, under: Names.Names) -> Names.Names:
  match next:
    case Names.Tip{}:
      Names.One{char, under}
    case Names.One{+old, set}:
      alone(Char.is_eq(old, char), old, set, char, under)
    case next:
      put(next, Names.bits(char), under)

# the set with the name that ends here too
def with.end(set: Names.Names) -> Names.Names:
  match set:
    case Names.Rest{rest}:
      match rest:
        case SNil{}:
          Names.Rest{SNil{}}
        case SCon{next, tail}:
          Names.Node{True{}, Names.One{next, Names.Rest{tail}}}
    case Names.Node{_, next}:
      Names.Node{True{}, next}
    case _:
      Names.Rest{SNil{}}

# the set with a name
def with(name: String, +set: Names.Names) -> Names.Names:  # noqa: L001 only proofs read it
  match name:
    case SNil{}:
      with.end(set)
    case SCon{+char, +tail}:
      match set:
        case Names.Rest{+rest}:
          Names.Node{ends(Names.Rest{rest}),
            put.one(fan(Names.Rest{rest}), char, with(tail, get(fan(Names.Rest{rest}), char)))}
        case Names.Node{+end, +next}:
          Names.Node{end, put.one(next, char, with(tail, get(next, char)))}
        case _:
          Names.Rest{SCon{char, tail}}

# --- keys ---

# a key is itself
def same.refl(key: List<&2, Bool>) -> {Names.same(key, key) == True{} : Bool}:
  match key:
    case Nil{}:
      {==}
    case Con{False{}, more}:
      same.refl(more)
    case Con{True{}, more}:
      same.refl(more)

# the same either way round
def same.sym(
  one: List<&2, Bool>,
  two: List<&2, Bool>
) -> {Names.same(one, two) == Names.same(two, one) : Bool}:
  match one two:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{False{}, xs} Con{False{}, ys}:
      same.sym(xs, ys)
    case Con{False{}, xs} Con{True{}, ys}:
      {==}
    case Con{True{}, xs} Con{False{}, ys}:
      {==}
    case Con{True{}, xs} Con{True{}, ys}:
      same.sym(xs, ys)

# a key before another's tail
def cons.cong(
  +bit: Bool,
  +one: List<&2, Bool>,
  +two: List<&2, Bool>,
  eq: {one == two : List<&2, Bool>}
) -> {bit <> one == bit <> two : List<&2, Bool>}:
  Equal.cong(List<&2, Bool>, List<&2, Bool>, xx => bit <> xx, one, two, eq)

# two that are the same are one
def same.equal(
  one: List<&2, Bool>,
  two: List<&2, Bool>,
  +both: {Names.same(one, two) == True{} : Bool}
) -> {one == two : List<&2, Bool>}:
  match one two:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      Empty.absurd({Nil{} == two : List<&2, Bool>}, Bools.impossible(both))
    case Con{_, _} Nil{}:
      Empty.absurd({one == Nil{} : List<&2, Bool>}, Bools.impossible(both))
    case Con{False{}, +xs} Con{False{}, +ys}:
      cons.cong(False{}, xs, ys, same.equal(xs, ys, both))
    case Con{False{}, xs} Con{True{}, ys}:
      Empty.absurd({False{} <> xs == True{} <> ys : List<&2, Bool>}, Bools.impossible(both))
    case Con{True{}, xs} Con{False{}, ys}:
      Empty.absurd({True{} <> xs == False{} <> ys : List<&2, Bool>}, Bools.impossible(both))
    case Con{True{}, +xs} Con{True{}, +ys}:
      cons.cong(True{}, xs, ys, same.equal(xs, ys, both))

# the same choice twice is made once
def pick.again(
  hit: Bool,
  one: Names.Names,
  two: Names.Names
) -> {Bool.pick(Names.Names, hit, one, Names.Tip{})
  == Bool.pick(Names.Names, hit, one, Bool.pick(Names.Names, hit, two, Names.Tip{})) : Names.Names}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# --- a fan ---

# what is under a key, once a key was put: the one put, or what was there
def Looks(  # noqa: L001 only proofs read it
  +key: List<&2, Bool>,
  +under: Names.Names,
  +sought: List<&2, Bool>,
  +was: Names.Names,
  now: Names.Names
) -> Type:
  {look(now, sought) == Bool.pick(Names.Names, Names.same(sought, key), under, was) : Names.Names}

# two keys that part are each under their own
def parted.look(
  one: List<&2, Bool>,
  +set: Names.Names,
  two: List<&2, Bool>,
  +under: Names.Names,
  sought: List<&2, Bool>,
  +differ: {Names.same(one, two) == False{} : Bool}
) -> {look(parted(one, set, two, under), sought)
  == Bool.pick(Names.Names, Names.same(sought, two), under,
    Bool.pick(Names.Names, Names.same(one, sought), set, Names.Tip{})) : Names.Names}:
  match one two sought:
    case Nil{} Nil{} _:
      Empty.absurd({look(under, sought) == Bool.pick(Names.Names, Names.same(sought, Nil{}), under,
        Bool.pick(Names.Names, Names.same(Nil{}, sought), set, Names.Tip{})) : Names.Names},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, differ)))
    case Nil{} Con{False{}, _} Nil{}:
      {==}
    case Nil{} Con{False{}, +ys} Con{False{}, +cs}:
      %same.sym(ys, cs) : {Bool.pick(Names.Names, Names.same(ys, cs), under, Names.Tip{})
        == Bool.pick(Names.Names, _, under, Names.Tip{}) : Names.Names}
      {==}
    case Nil{} Con{False{}, _} Con{True{}, _}:
      {==}
    case Nil{} Con{True{}, _} Nil{}:
      {==}
    case Nil{} Con{True{}, _} Con{False{}, _}:
      {==}
    case Nil{} Con{True{}, +ys} Con{True{}, +cs}:
      %same.sym(ys, cs) : {Bool.pick(Names.Names, Names.same(ys, cs), under, Names.Tip{})
        == Bool.pick(Names.Names, _, under, Names.Tip{}) : Names.Names}
      {==}
    case Con{False{}, _} Nil{} Nil{}:
      {==}
    case Con{False{}, _} Nil{} Con{False{}, _}:
      {==}
    case Con{False{}, _} Nil{} Con{True{}, _}:
      {==}
    case Con{True{}, _} Nil{} Nil{}:
      {==}
    case Con{True{}, _} Nil{} Con{False{}, _}:
      {==}
    case Con{True{}, _} Nil{} Con{True{}, _}:
      {==}
    case Con{False{}, _} Con{False{}, _} Nil{}:
      {==}
    case Con{False{}, +xs} Con{False{}, +ys} Con{False{}, +cs}:
      parted.look(xs, set, ys, under, cs, differ)
    case Con{False{}, _} Con{False{}, _} Con{True{}, _}:
      {==}
    case Con{True{}, _} Con{True{}, _} Nil{}:
      {==}
    case Con{True{}, _} Con{True{}, _} Con{False{}, _}:
      {==}
    case Con{True{}, +xs} Con{True{}, +ys} Con{True{}, +cs}:
      parted.look(xs, set, ys, under, cs, differ)
    case Con{False{}, _} Con{True{}, _} Nil{}:
      {==}
    case Con{False{}, +xs} Con{True{}, _} Con{False{}, +cs}:
      {==}
    case Con{False{}, +xs} Con{True{}, +ys} Con{True{}, +cs}:
      %same.sym(ys, cs) : {Bool.pick(Names.Names, Names.same(ys, cs), under, Names.Tip{})
        == Bool.pick(Names.Names, _, under, Names.Tip{}) : Names.Names}
      {==}
    case Con{True{}, _} Con{False{}, _} Nil{}:
      {==}
    case Con{True{}, +xs} Con{False{}, +ys} Con{False{}, +cs}:
      %same.sym(ys, cs) : {Bool.pick(Names.Names, Names.same(ys, cs), under, Names.Tip{})
        == Bool.pick(Names.Names, _, under, Names.Tip{}) : Names.Names}
      {==}
    case Con{True{}, +xs} Con{False{}, _} Con{True{}, +cs}:
      {==}

# `parted` is never `Tip` or a lone character, so `get` looks into it
def parted.get(
  one: List<&2, Bool>,
  +set: Names.Names,
  two: List<&2, Bool>,
  +under: Names.Names,
  +char: Char,
  +differ: {Names.same(one, two) == False{} : Bool}
) -> {get(parted(one, set, two, under), char) == look(parted(one, set, two, under), Names.bits(char)) : Names.Names}:
  match one two:
    case Nil{} Nil{}:
      Empty.absurd({get(under, char) == look(under, Names.bits(char)) : Names.Names},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, differ)))
    case Nil{} Con{False{}, _}:
      {==}
    case Nil{} Con{True{}, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{False{}, _} Con{False{}, _}:
      {==}
    case Con{True{}, _} Con{True{}, _}:
      {==}
    case Con{False{}, _} Con{True{}, _}:
      {==}
    case Con{True{}, _} Con{False{}, _}:
      {==}

# a leaf, once a key was put
def leafed.look(
  hit: Bool,
  +other: List<&2, Bool>,
  +set: Names.Names,
  +key: List<&2, Bool>,
  +under: Names.Names,
  +sought: List<&2, Bool>,
  +eq: {Names.same(other, key) == hit : Bool}
) -> Looks(key, under, sought, look(Names.Leaf{other, set}, sought), leafed(hit, other, set, key, under)):
  match hit:
    case True{}:
      %same.equal(other, key, eq) : {Bool.pick(Names.Names, Names.same(other, sought), under, Names.Tip{})
        == Bool.pick(Names.Names, Names.same(sought, _), under,
          Bool.pick(Names.Names, Names.same(other, sought), set, Names.Tip{})) : Names.Names}
      %same.sym(other, sought) : {Bool.pick(Names.Names, Names.same(other, sought), under, Names.Tip{})
        == Bool.pick(Names.Names, _, under,
          Bool.pick(Names.Names, Names.same(other, sought), set, Names.Tip{})) : Names.Names}
      pick.again(Names.same(other, sought), under, set)
    case False{}:
      parted.look(other, set, key, under, sought, eq)

# a place where there was nothing, with a leaf
def leaf.look(
  +key: List<&2, Bool>,
  +under: Names.Names,
  +sought: List<&2, Bool>
) -> {look(Names.Leaf{key, under}, sought)
  == Bool.pick(Names.Names, Names.same(sought, key), under, Names.Tip{}) : Names.Names}:
  %same.sym(key, sought) : {Bool.pick(Names.Names, Names.same(key, sought), under, Names.Tip{})
    == Bool.pick(Names.Names, _, under, Names.Tip{}) : Names.Names}
  {==}

# a fan with a key put has it, and what it had under every other
def put.look(
  set: Names.Names,
  +key: List<&2, Bool>,
  +under: Names.Names,
  +sought: List<&2, Bool>
) -> Looks(key, under, sought, look(set, sought), put(set, key, under)):
  match set:
    case Names.Leaf{+other, +old}:
      leafed.look(Names.same(other, key), other, old, key, under, sought, {==})
    case Names.Fork{here, no, yes}:
      match key sought:
        case Nil{} Nil{}:
          {==}
        case Nil{} Con{False{}, _}:
          {==}
        case Nil{} Con{True{}, _}:
          {==}
        case Con{False{}, _} Nil{}:
          {==}
        case Con{True{}, _} Nil{}:
          {==}
        case Con{True{}, more} Con{True{}, next}:
          put.look(yes, more, under, next)
        case Con{False{}, more} Con{False{}, next}:
          put.look(no, more, under, next)
        case Con{True{}, _} Con{False{}, _}:
          {==}
        case Con{False{}, _} Con{True{}, _}:
          {==}
    case Names.Tip{}:
      leaf.look(key, under, sought)
    case Names.Rest{_}:
      leaf.look(key, under, sought)
    case Names.Node{_, _}:
      leaf.look(key, under, sought)
    case Names.One{_, _}:
      leaf.look(key, under, sought)

# --- characters ---

# the bit taken back onto the word it came from
def bits.back(
  pp: Nat,
  got: Sigma<&2, &2, Word(pp), _ => List<&2, Bool>>
) -> Sigma<&2, &2, Word.Con<pp>, _ => List<&2, Bool>>:
  match got:
    case Tuple{word, more}:
      match more:
        case Con{bit, rest}:
          (WCon{bit, word}, rest)
        case Nil{}:
          (WCon{False{}, word}, Nil{})

# the bits of two words are the same only for one word
def bits.one(
  nn: Nat,
  one: Word(nn),
  two: Word(nn),
  +more: List<&2, Bool>,
  +other: List<&2, Bool>,
  eq: {Names.bits.go(nn, one, more) == Names.bits.go(nn, two, other) : List<&2, Bool>}
) -> {(one, more) == (two, other) : Sigma<&2, &2, Word(nn), _ => List<&2, Bool>>}:
  match nn one two:
    case 0n WNil{} WNil{}:
      Equal.cong(List<&2, Bool>, Sigma<&2, &2, Word.Nil, _ => List<&2, Bool>>, xx => (WNil{}, xx), more, other, eq)
    case 1n+(+pp) WCon{+x, +xs} WCon{+y, +ys}:
      Equal.cong(Sigma<&2, &2, Word(pp), _ => List<&2, Bool>>, Sigma<&2, &2, Word.Con<pp>, _ => List<&2, Bool>>,
        got => bits.back(pp, got), (xs, x <> more), (ys, y <> other), bits.one(pp, xs, ys, x <> more, y <> other, eq))

# the character of a word
def bits.of(got: Sigma<&2, &2, Word(32n), _ => List<&2, Bool>>) -> Char:
  match got:
    case Tuple{word, _}:
      Chr{U32{word}}

# two characters with the same bits are one
def bits.char(
  one: Char,
  two: Char,
  +eq: {Names.same(Names.bits(one), Names.bits(two)) == True{} : Bool}
) -> {one == two : Char}:
  match one two:
    case Chr{U32{+x}} Chr{U32{+y}}:
      Equal.cong(Sigma<&2, &2, Word(32n), _ => List<&2, Bool>>, Char, got => bits.of(got),
        (x, Nil{}), (y, Nil{}),
        bits.one(32n, x, y, Nil{}, Nil{}, same.equal(Names.bits.go(32n, x, Nil{}), Names.bits.go(32n, y, Nil{}), eq)))

# two that `is_eq` takes for the same are one
def char.equal(
  one: Char,
  two: Char,
  +eq: {Char.is_eq(one, two) == True{} : Bool}
) -> {one == two : Char}:
  match one two:
    case Chr{+x} Chr{+y}:
      Equal.cong(U32, Char, xx => Chr{xx}, x, y, Text.number_equal(x, y, eq))

# two characters are the same when their bits are
def alike.on(
  first: Bool,
  second: Bool,
  +one: Char,
  +two: Char,
  +e1: {Char.is_eq(one, two) == first : Bool},
  +e2: {Names.same(Names.bits(one), Names.bits(two)) == second : Bool}
) -> {first == second : Bool}:
  match first second:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Equal.trans(Bool, True{}, Names.same(Names.bits(one), Names.bits(two)), False{},
        %char.equal(one, two, e1) : {True{} == Names.same(Names.bits(one), Names.bits(_)) : Bool}
        Equal.sym(Bool, Names.same(Names.bits(one), Names.bits(one)), True{}, same.refl(Names.bits(one))), e2)
    case False{} True{}:
      Equal.trans(Bool, False{}, Char.is_eq(one, two), True{},
        Equal.sym(Bool, Char.is_eq(one, two), False{}, e1),
        %bits.char(one, two, e2) : {Char.is_eq(one, _) == True{} : Bool}
        Text.char_same(one))

# so `is_eq` says what the bits say
def alike(
  +one: Char,
  +two: Char
) -> {Char.is_eq(one, two) == Names.same(Names.bits(one), Names.bits(two)) : Bool}:
  alike.on(Char.is_eq(one, two), Names.same(Names.bits(one), Names.bits(two)), one, two, {==}, {==})

# in either order
def alike.sym(+one: Char, +two: Char) -> {Char.is_eq(one, two) == Char.is_eq(two, one) : Bool}:
  Equal.trans(Bool, Char.is_eq(one, two), Names.same(Names.bits(one), Names.bits(two)), Char.is_eq(two, one),
    alike(one, two),
    Equal.trans(Bool, Names.same(Names.bits(one), Names.bits(two)), Names.same(Names.bits(two), Names.bits(one)),
      Char.is_eq(two, one), same.sym(Names.bits(one), Names.bits(two)),
      Equal.sym(Bool, Char.is_eq(two, one), Names.same(Names.bits(two), Names.bits(one)), alike(two, one))))

# --- what comes next ---

# the place a character leads to, once one was put: the one put, or what was
def Gets(  # noqa: L001 only proofs read it
  +char: Char,
  +under: Names.Names,
  +sought: Char,
  +was: Names.Names,
  now: Names.Names
) -> Type:
  {get(now, sought) == Bool.pick(Names.Names, Char.is_eq(sought, char), under, was) : Names.Names}

# the one character there was, once one was put
def alone.get(
  hit: Bool,
  +old: Char,
  +set: Names.Names,
  +char: Char,
  +under: Names.Names,
  +sought: Char,
  +eq: {Char.is_eq(old, char) == hit : Bool}
) -> Gets(char, under, sought, get(Names.One{old, set}, sought), alone(hit, old, set, char, under)):
  match hit:
    case True{}:
      %char.equal(old, char, eq) : {Bool.pick(Names.Names, Char.is_eq(old, sought), under, Names.Tip{})
        == Bool.pick(Names.Names, Char.is_eq(sought, _), under,
          Bool.pick(Names.Names, Char.is_eq(old, sought), set, Names.Tip{})) : Names.Names}
      %alike.sym(old, sought) : {Bool.pick(Names.Names, Char.is_eq(old, sought), under, Names.Tip{})
        == Bool.pick(Names.Names, _, under,
          Bool.pick(Names.Names, Char.is_eq(old, sought), set, Names.Tip{})) : Names.Names}
      pick.again(Char.is_eq(old, sought), under, set)
    case False{}:
      +differ = {Equal.trans(Bool, Names.same(Names.bits(old), Names.bits(char)), Char.is_eq(old, char), False{},
        Equal.sym(Bool, Char.is_eq(old, char), Names.same(Names.bits(old), Names.bits(char)), alike(old, char)), eq)
        : {Names.same(Names.bits(old), Names.bits(char)) == False{} : Bool}}
      %Equal.sym(Names.Names, get(parted(Names.bits(old), set, Names.bits(char), under), sought),
          look(parted(Names.bits(old), set, Names.bits(char), under), Names.bits(sought)),
          parted.get(Names.bits(old), set, Names.bits(char), under, sought, differ)) :
        {_ == Bool.pick(Names.Names, Char.is_eq(sought, char), under,
          Bool.pick(Names.Names, Char.is_eq(old, sought), set, Names.Tip{}))
          : Names.Names}
      %Equal.sym(Bool, Char.is_eq(sought, char), Names.same(Names.bits(sought), Names.bits(char)),
          alike(sought, char)) :
        {look(parted(Names.bits(old), set, Names.bits(char), under), Names.bits(sought))
          == Bool.pick(Names.Names, _, under, Bool.pick(Names.Names, Char.is_eq(old, sought), set, Names.Tip{}))
          : Names.Names}
      %Equal.sym(Bool, Char.is_eq(old, sought), Names.same(Names.bits(old), Names.bits(sought)), alike(old, sought)) :
        {look(parted(Names.bits(old), set, Names.bits(char), under), Names.bits(sought))
          == Bool.pick(Names.Names, Names.same(Names.bits(sought), Names.bits(char)), under,
            Bool.pick(Names.Names, _, set, Names.Tip{})) : Names.Names}
      parted.look(Names.bits(old), set, Names.bits(char), under, Names.bits(sought), differ)

# so is what a leaf becomes
def leafed.get(
  hit: Bool,
  +other: List<&2, Bool>,
  +set: Names.Names,
  +key: List<&2, Bool>,
  +under: Names.Names,
  +sought: Char,
  +eq: {Names.same(other, key) == hit : Bool}
) -> {get(leafed(hit, other, set, key, under), sought)
  == look(leafed(hit, other, set, key, under), Names.bits(sought)) : Names.Names}:
  match hit:
    case True{}:
      {==}
    case False{}:
      parted.get(other, set, key, under, sought, eq)

# what `put` makes is looked into by `get`
def put.get(
  set: Names.Names,
  +key: List<&2, Bool>,
  +under: Names.Names,
  +sought: Char
) -> {get(put(set, key, under), sought) == look(put(set, key, under), Names.bits(sought)) : Names.Names}:
  match set:
    case Names.Leaf{+other, +old}:
      leafed.get(Names.same(other, key), other, old, key, under, sought, {==})
    case Names.Fork{here, no, yes}:
      match key:
        case Nil{}:
          {==}
        case Con{True{}, _}:
          {==}
        case Con{False{}, _}:
          {==}
    case Names.Tip{}:
      {==}
    case Names.Rest{_}:
      {==}
    case Names.Node{_, _}:
      {==}
    case Names.One{_, _}:
      {==}

# a fan under a node, once a character was put
def fan.get(
  +next: Names.Names,
  +char: Char,
  +under: Names.Names,
  +sought: Char
) -> {get(put(next, Names.bits(char), under), sought)
  == Bool.pick(Names.Names, Char.is_eq(sought, char), under, look(next, Names.bits(sought))) : Names.Names}:
  %Equal.sym(Names.Names, get(put(next, Names.bits(char), under), sought),
      look(put(next, Names.bits(char), under), Names.bits(sought)), put.get(next, Names.bits(char), under, sought)) :
    {_ == Bool.pick(Names.Names, Char.is_eq(sought, char), under, look(next, Names.bits(sought))) : Names.Names}
  %Equal.sym(Bool, Char.is_eq(sought, char), Names.same(Names.bits(sought), Names.bits(char)), alike(sought, char)) :
    {look(put(next, Names.bits(char), under), Names.bits(sought))
      == Bool.pick(Names.Names, _, under, look(next, Names.bits(sought))) : Names.Names}
  put.look(next, Names.bits(char), under, Names.bits(sought))

# what comes next has the character put, and what it had under every other
def one.get(
  next: Names.Names,
  +char: Char,
  +under: Names.Names,
  +sought: Char
) -> Gets(char, under, sought, get(next, sought), put.one(next, char, under)):
  match next:
    case Names.Tip{}:
      %alike.sym(char, sought) : {Bool.pick(Names.Names, Char.is_eq(char, sought), under, Names.Tip{})
        == Bool.pick(Names.Names, _, under, Names.Tip{}) : Names.Names}
      {==}
    case Names.One{+old, +set}:
      alone.get(Char.is_eq(old, char), old, set, char, under, sought, {==})
    case Names.Rest{+rest}:
      fan.get(Names.Rest{rest}, char, under, sought)
    case Names.Node{+end, +more}:
      fan.get(Names.Node{end, more}, char, under, sought)
    case Names.Leaf{+key, +set}:
      fan.get(Names.Leaf{key, set}, char, under, sought)
    case Names.Fork{+here, +no, +yes}:
      fan.get(Names.Fork{here, no, yes}, char, under, sought)

# --- names ---

# nothing is in `Tip`
def nothing(name: String) -> {has(name, Names.Tip{}) == False{} : Bool}:
  match name:
    case SNil{}:
      {==}
    case SCon{_, tail}:
      nothing(tail)

# by whether the first characters are the same
def rest.on(
  hit: Bool,
  +tail: String,
  +more: String,
  later: {has(tail, Names.Rest{more}) == String.eq(tail, more) : Bool}
) -> {has(tail, Bool.pick(Names.Names, hit, Names.Rest{more}, Names.Tip{})) == String.eq.go(tail, more, hit) : Bool}:
  match hit:
    case True{}:
      later
    case False{}:
      nothing(tail)

# a lone name is the only one kept
def rest.has(name: String, rest: String) -> {has(name, Names.Rest{rest}) == String.eq(name, rest) : Bool}:
  match name rest:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_, _}:
      {==}
    case SCon{_, tail} SNil{}:
      nothing(tail)
    case SCon{+char, +tail} SCon{+next, +more}:
      %Equal.sym(Bool, Char.is_eq(char, next), Char.is_eq(next, char), alike.sym(char, next)) :
        {has(tail, Bool.pick(Names.Names, Char.is_eq(next, char), Names.Rest{more}, Names.Tip{}))
          == String.eq.go(tail, more, _) : Bool}
      rest.on(Char.is_eq(next, char), tail, more, rest.has(tail, more))

# --- the same, along a way back up ---

# the set of a `Found`
def at.set(found: Names.Found) -> Names.Names:
  match found:
    case Names.Found{set, _}:
      set

# its way back up
def at.trail(found: Names.Found) -> List<&2, Names.Step>:
  match found:
    case Names.Found{_, trail}:
      trail

# put together along `apart`'s way back, it is `parted`
def apart.plug(
  one: List<&2, Bool>,
  +set: Names.Names,
  two: List<&2, Bool>,
  +trail: List<&2, Names.Step>,
  +under: Names.Names
) -> {Names.plug(at.trail(Names.apart(one, set, two, trail)), under)
  == Names.plug(trail, parted(one, set, two, under)) : Names.Names}:
  match one two:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{False{}, xs} Con{False{}, ys}:
      apart.plug(xs, set, ys, Names.Side{False{}, Names.Tip{}, Names.Tip{}} <> trail, under)
    case Con{True{}, xs} Con{True{}, ys}:
      apart.plug(xs, set, ys, Names.Side{True{}, Names.Tip{}, Names.Tip{}} <> trail, under)
    case Con{False{}, _} Con{True{}, _}:
      {==}
    case Con{True{}, _} Con{False{}, _}:
      {==}

# `apart` gives a new place
def apart.new(
  one: List<&2, Bool>,
  +set: Names.Names,
  two: List<&2, Bool>,
  +trail: List<&2, Names.Step>
) -> {at.set(Names.apart(one, set, two, trail)) == Names.Tip{} : Names.Names}:
  match one two:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{False{}, xs} Con{False{}, ys}:
      apart.new(xs, set, ys, Names.Side{False{}, Names.Tip{}, Names.Tip{}} <> trail)
    case Con{True{}, xs} Con{True{}, ys}:
      apart.new(xs, set, ys, Names.Side{True{}, Names.Tip{}, Names.Tip{}} <> trail)
    case Con{False{}, _} Con{True{}, _}:
      {==}
    case Con{True{}, _} Con{False{}, _}:
      {==}

# a leaf met, along its way back
def met.plug(
  hit: Bool,
  +other: List<&2, Bool>,
  +set: Names.Names,
  +key: List<&2, Bool>,
  +trail: List<&2, Names.Step>,
  +under: Names.Names
) -> {Names.plug(at.trail(Names.met(hit, other, set, key, trail)), under)
  == Names.plug(trail, leafed(hit, other, set, key, under)) : Names.Names}:
  match hit:
    case True{}:
      {==}
    case False{}:
      apart.plug(other, set, key, trail, under)

# `seek`'s way back puts the set together as `put` does
def seek.plug(
  set: Names.Names,
  +key: List<&2, Bool>,
  +trail: List<&2, Names.Step>,
  +under: Names.Names
) -> {Names.plug(at.trail(Names.seek(set, key, trail)), under)
  == Names.plug(trail, put(set, key, under)) : Names.Names}:
  match set:
    case Names.Leaf{+other, +old}:
      met.plug(Names.same(other, key), other, old, key, trail, under)
    case Names.Fork{+here, +no, +yes}:
      match key:
        case Nil{}:
          {==}
        case Con{True{}, more}:
          seek.plug(yes, more, Names.Side{True{}, here, no} <> trail, under)
        case Con{False{}, more}:
          seek.plug(no, more, Names.Side{False{}, here, yes} <> trail, under)
    case Names.Tip{}:
      {==}
    case Names.Rest{_}:
      {==}
    case Names.Node{_, _}:
      {==}
    case Names.One{_, _}:
      {==}

# the set a leaf met gives
def met.set(
  hit: Bool,
  +other: List<&2, Bool>,
  +set: Names.Names,
  +key: List<&2, Bool>,
  +trail: List<&2, Names.Step>
) -> {at.set(Names.met(hit, other, set, key, trail))
  == Bool.pick(Names.Names, hit, set, Names.Tip{}) : Names.Names}:
  match hit:
    case True{}:
      {==}
    case False{}:
      apart.new(other, set, key, trail)

# `seek` goes where `look` says
def seek.set(
  set: Names.Names,
  +key: List<&2, Bool>,
  +trail: List<&2, Names.Step>
) -> {at.set(Names.seek(set, key, trail)) == look(set, key) : Names.Names}:
  match set:
    case Names.Leaf{+other, +old}:
      met.set(Names.same(other, key), other, old, key, trail)
    case Names.Fork{+here, +no, +yes}:
      match key:
        case Nil{}:
          {==}
        case Con{True{}, more}:
          seek.set(yes, more, Names.Side{True{}, here, no} <> trail)
        case Con{False{}, more}:
          seek.set(no, more, Names.Side{False{}, here, yes} <> trail)
    case Names.Tip{}:
      {==}
    case Names.Rest{_}:
      {==}
    case Names.Node{_, _}:
      {==}
    case Names.One{_, _}:
      {==}

# the lone character met, along its way back
def lone.plug(
  hit: Bool,
  +old: Char,
  +set: Names.Names,
  +char: Char,
  +trail: List<&2, Names.Step>,
  +under: Names.Names
) -> {Names.plug(at.trail(Names.lone(hit, old, set, char, trail)), under)
  == Names.plug(trail, alone(hit, old, set, char, under)) : Names.Names}:
  match hit:
    case True{}:
      {==}
    case False{}:
      apart.plug(Names.bits(old), set, Names.bits(char), trail, under)

# `follow`'s way back puts the set together as `put.one` does
def follow.plug(
  next: Names.Names,
  +char: Char,
  +trail: List<&2, Names.Step>,
  +under: Names.Names
) -> {Names.plug(at.trail(Names.follow(next, char, trail)), under)
  == Names.plug(trail, put.one(next, char, under)) : Names.Names}:
  match next:
    case Names.Tip{}:
      {==}
    case Names.One{+old, +set}:
      lone.plug(Char.is_eq(old, char), old, set, char, trail, under)
    case Names.Rest{+rest}:
      seek.plug(Names.Rest{rest}, Names.bits(char), trail, under)
    case Names.Node{+end, +more}:
      seek.plug(Names.Node{end, more}, Names.bits(char), trail, under)
    case Names.Leaf{+key, +set}:
      seek.plug(Names.Leaf{key, set}, Names.bits(char), trail, under)
    case Names.Fork{+here, +no, +yes}:
      seek.plug(Names.Fork{here, no, yes}, Names.bits(char), trail, under)

# the set the lone character gives
def lone.set(
  hit: Bool,
  +old: Char,
  +set: Names.Names,
  +char: Char,
  +trail: List<&2, Names.Step>
) -> {at.set(Names.lone(hit, old, set, char, trail))
  == Bool.pick(Names.Names, hit, set, Names.Tip{}) : Names.Names}:
  match hit:
    case True{}:
      {==}
    case False{}:
      apart.new(Names.bits(old), set, Names.bits(char), trail)

# `follow` goes where `get` says
def follow.set(
  next: Names.Names,
  +char: Char,
  +trail: List<&2, Names.Step>
) -> {at.set(Names.follow(next, char, trail)) == get(next, char) : Names.Names}:
  match next:
    case Names.Tip{}:
      {==}
    case Names.One{+old, +set}:
      lone.set(Char.is_eq(old, char), old, set, char, trail)
    case Names.Rest{+rest}:
      seek.set(Names.Rest{rest}, Names.bits(char), trail)
    case Names.Node{+end, +more}:
      seek.set(Names.Node{end, more}, Names.bits(char), trail)
    case Names.Leaf{+key, +set}:
      seek.set(Names.Leaf{key, set}, Names.bits(char), trail)
    case Names.Fork{+here, +no, +yes}:
      seek.set(Names.Fork{here, no, yes}, Names.bits(char), trail)

# what `add.at` answers from a place
def Adds(  # noqa: L001 only proofs read it
  +name: String,
  +set: Names.Names,
  +trail: List<&2, Names.Step>,
  found: Names.Found
) -> Type:
  {Names.add.at(name, found) == (has(name, set), Names.plug(trail, with(name, set))) : Names.Added()}

# past one character, from what `follow` found
def past(
  +tail: String,
  +next: Names.Names,
  +char: Char,
  +end: Bool,
  +trail: List<&2, Names.Step>,
  found: Names.Found,
  +eq: {Names.follow(next, char, Names.Above{end} <> trail) == found : Names.Found},
  rest: @+there: Names.Names -> @+back: List<&2, Names.Step> -> Adds(tail, there, back, Names.Found{there, back})
) -> {Names.add.at(tail, found)
  == (has(tail, get(next, char)), Names.plug(trail, Names.Node{end, put.one(next, char, with(tail, get(next, char)))}))
  : Names.Added()}:
  match found:
    case Names.Found{+there, +back}:
      +there_is = {Equal.trans(Names.Names, there, at.set(Names.follow(next, char, Names.Above{end} <> trail)),
        get(next, char),
        Equal.cong(Names.Found, Names.Names, ff => at.set(ff), Names.Found{there, back},
          Names.follow(next, char, Names.Above{end} <> trail),
          Equal.sym(Names.Found, Names.follow(next, char, Names.Above{end} <> trail),
            Names.Found{there, back}, eq)),
        follow.set(next, char, Names.Above{end} <> trail))
        : {there == get(next, char) : Names.Names}}
      +back_is = {Equal.trans(Names.Names, Names.plug(back, with(tail, get(next, char))),
        Names.plug(at.trail(Names.follow(next, char, Names.Above{end} <> trail)), with(tail, get(next, char))),
        Names.plug(Names.Above{end} <> trail, put.one(next, char, with(tail, get(next, char)))),
        Equal.cong(Names.Found, Names.Names, ff => Names.plug(at.trail(ff), with(tail, get(next, char))),
          Names.Found{there, back}, Names.follow(next, char, Names.Above{end} <> trail),
          Equal.sym(Names.Found, Names.follow(next, char, Names.Above{end} <> trail),
            Names.Found{there, back}, eq)),
        follow.plug(next, char, Names.Above{end} <> trail, with(tail, get(next, char))))
        : {Names.plug(back, with(tail, get(next, char)))
          == Names.plug(trail, Names.Node{end, put.one(next, char, with(tail, get(next, char)))}) : Names.Names}}
      %back_is : {Names.add.at(tail, Names.Found{there, back}) == (has(tail, get(next, char)), _) : Names.Added()}
      %there_is : {Names.add.at(tail, Names.Found{there, back}) == (has(tail, _), Names.plug(back, with(tail, _)))
        : Names.Added()}
      rest(there, back)

# a name kept where there is no set yet
def fresh(
  +tail: String,
  +kept: Names.Names
) -> {(False{}, kept) == (has(tail, Names.Tip{}), kept) : Names.Added()}:
  %Equal.sym(Bool, has(tail, Names.Tip{}), False{}, nothing(tail)) : {(False{}, kept) == (_, kept) : Names.Added()}
  {==}

# the end of a name
def ended.is(
  set: Names.Names,
  +trail: List<&2, Names.Step>
) -> {Names.ended(set, trail) == (ends(set), Names.plug(trail, with(SNil{}, set))) : Names.Added()}:
  match set:
    case Names.Rest{rest}:
      match rest:
        case SNil{}:
          {==}
        case SCon{_, _}:
          {==}
    case Names.Tip{}:
      {==}
    case Names.Node{_, _}:
      {==}
    case Names.One{_, _}:
      {==}
    case Names.Leaf{_, _}:
      {==}
    case Names.Fork{_, _, _}:
      {==}

# `add.at` says whether the name was there, and puts it in
def add.is(  # noqa: S011 a case for each node the set has
  name: String,
  +set: Names.Names,
  +trail: List<&2, Names.Step>
) -> Adds(name, set, trail, Names.Found{set, trail}):
  match name:
    case SNil{}:
      ended.is(set, trail)
    case SCon{+char, +tail}:
      match set:
        case Names.Rest{rest}:
          match rest:
            case SNil{}:
              +found = {Names.follow(Names.Tip{}, char, Names.Above{True{}} <> trail) : Names.Found}
              past(tail, Names.Tip{}, char, True{}, trail, found, {==},
                there => back => add.is(tail, there, back))
            case SCon{+next, +more}:
              +found = {Names.follow(Names.One{next, Names.Rest{more}}, char, Names.Above{False{}} <> trail)
                : Names.Found}
              past(tail, Names.One{next, Names.Rest{more}}, char, False{}, trail, found, {==},
                there => back => add.is(tail, there, back))
        case Names.Node{+end, +next}:
          +found = {Names.follow(next, char, Names.Above{end} <> trail) : Names.Found}
          past(tail, next, char, end, trail, found, {==}, there => back => add.is(tail, there, back))
        case Names.Tip{}:
          fresh(tail, Names.plug(trail, Names.Rest{SCon{char, tail}}))
        case Names.One{_, _}:
          fresh(tail, Names.plug(trail, Names.Rest{SCon{char, tail}}))
        case Names.Leaf{_, _}:
          fresh(tail, Names.plug(trail, Names.Rest{SCon{char, tail}}))
        case Names.Fork{_, _, _}:
          fresh(tail, Names.plug(trail, Names.Rest{SCon{char, tail}}))

# a choice between a thing and itself
def both.ways(hit: Bool, value: Bool) -> {value == Bool.pick(Bool, hit, value, value) : Bool}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

# nothing is added to a yes or a no by `False`
def or.none(value: Bool) -> {value == Bool.or(value, False{}) : Bool}:
  match value:
    case True{}:
      {==}
    case False{}:
      {==}

# a yes or a no is itself with `False` before it
def none.or(value: Bool) -> {value == Bool.or(False{}, value) : Bool}:
  match value:
    case True{}:
      {==}
    case False{}:
      {==}

# where there was no set, the name kept is all there is
def kept.has(
  +name: String,
  +sought: String,
  +was: Bool,
  +none: {was == False{} : Bool}
) -> {has(sought, Names.Rest{name}) == Bool.or(String.eq(sought, name), was) : Bool}:
  %Equal.sym(Bool, was, False{}, none) : {has(sought, Names.Rest{name}) == Bool.or(String.eq(sought, name), _) : Bool}
  Equal.trans(Bool, has(sought, Names.Rest{name}), String.eq(sought, name),
    Bool.or(String.eq(sought, name), False{}), rest.has(sought, name),
    or.none(String.eq(sought, name)))

# by whether it is the character put
def node.on(
  hit: Bool,
  +char: Char,
  +tail: String,
  +there: Names.Names,
  +next: Names.Names,
  +first: Char,
  +more: String,
  +eq: {Char.is_eq(first, char) == hit : Bool},
  +later: {has(more, there) == Bool.or(String.eq(more, tail), has(more, get(next, char))) : Bool}
) -> {has(more, Bool.pick(Names.Names, hit, there, get(next, first)))
  == Bool.or(String.eq.go(more, tail, hit), has(more, get(next, first))) : Bool}:
  match hit:
    case True{}:
      %Equal.sym(Char, first, char, char.equal(first, char, eq)) :
        {has(more, there) == Bool.or(String.eq(more, tail), has(more, get(next, _))) : Bool}
      later
    case False{}:
      {==}

# what is under a character once one of them was put
def put.got(char: Char, there: Names.Names, other: Names.Names, first: Char) -> Names.Names:
  Bool.pick(Names.Names, Char.is_eq(first, char), there, other)

# past the first character of the name sought, under a node
def node.has(
  +char: Char,
  +tail: String,
  +there: Names.Names,
  +next: Names.Names,
  +next.put: Names.Names,
  +first: Char,
  +more: String,
  +gets: {get(next.put, first) == put.got(char, there, get(next, first), first) : Names.Names},
  +later: {has(more, there) == Bool.or(String.eq(more, tail), has(more, get(next, char))) : Bool}
) -> {has(more, get(next.put, first))
  == Bool.or(String.eq.go(more, tail, Char.is_eq(first, char)), has(more, get(next, first))) : Bool}:
  %Equal.sym(Names.Names, get(next.put, first), put.got(char, there, get(next, first), first), gets) :
    {has(more, _) == Bool.or(String.eq.go(more, tail, Char.is_eq(first, char)), has(more, get(next, first))) : Bool}
  node.on(Char.is_eq(first, char), char, tail, there, next, first, more, {==}, later)

# a place where no name stands has none
def junk.has(
  name: String,
  +set: Names.Names,
  +end: {ends(set) == False{} : Bool},
  +next: {fan(set) == Names.Tip{} : Names.Names}
) -> {has(name, set) == False{} : Bool}:
  match name:
    case SNil{}:
      end
    case SCon{+char, +tail}:
      %Equal.sym(Names.Names, fan(set), Names.Tip{}, next) : {has(tail, get(_, char)) == False{} : Bool}
      nothing(tail)

# a set with a name has it, and what it had
def with.has(
  name: String,
  sought: String,
  +set: Names.Names
) -> {has(sought, with(name, set)) == Bool.or(String.eq(sought, name), has(sought, set)) : Bool}:
  match name sought:
    case SNil{} SNil{}:
      match set:
        case Names.Rest{rest}:
          match rest:
            case SNil{}:
              {==}
            case SCon{_, _}:
              {==}
        case Names.Node{_, _}:
          {==}
        case Names.Tip{}:
          {==}
        case Names.One{_, _}:
          {==}
        case Names.Leaf{_, _}:
          {==}
        case Names.Fork{_, _, _}:
          {==}
    case SNil{} SCon{+first, +more}:
      match set:
        case Names.Rest{rest}:
          match rest:
            case SNil{}:
              none.or(has(more, Names.Tip{}))
            case SCon{+next, +tail}:
              none.or(has(more, get(Names.One{next, Names.Rest{tail}}, first)))
        case Names.Node{_, +next}:
          none.or(has(more, get(next, first)))
        case Names.Tip{}:
          none.or(has(more, Names.Tip{}))
        case Names.One{_, _}:
          none.or(has(more, Names.Tip{}))
        case Names.Leaf{_, _}:
          none.or(has(more, Names.Tip{}))
        case Names.Fork{_, _, _}:
          none.or(has(more, Names.Tip{}))
    case SCon{+char, +tail} SNil{}:
      match set:
        case Names.Rest{+rest}:
          none.or(ends(Names.Rest{rest}))
        case Names.Node{+end, _}:
          none.or(end)
        case Names.Tip{}:
          {==}
        case Names.One{_, _}:
          {==}
        case Names.Leaf{_, _}:
          {==}
        case Names.Fork{_, _, _}:
          {==}
    case SCon{+char, +tail} SCon{+first, +more}:
      match set:
        case Names.Rest{+rest}:
          +next = {fan(Names.Rest{rest}) : Names.Names}
          +there = {with(tail, get(next, char)) : Names.Names}
          node.has(char, tail, there, next, put.one(next, char, there), first, more,
            one.get(next, char, there, first), with.has(tail, more, get(next, char)))
        case Names.Node{+end, +next}:
          +there = {with(tail, get(next, char)) : Names.Names}
          node.has(char, tail, there, next, put.one(next, char, there), first, more,
            one.get(next, char, there, first), with.has(tail, more, get(next, char)))
        case Names.Tip{}:
          kept.has(SCon{char, tail}, SCon{first, more}, has(SCon{first, more}, Names.Tip{}), nothing(SCon{first, more}))
        case Names.One{+old, +under}:
          kept.has(SCon{char, tail}, SCon{first, more}, has(SCon{first, more}, Names.One{old, under}),
            junk.has(SCon{first, more}, Names.One{old, under}, {==}, {==}))
        case Names.Leaf{+key, +under}:
          kept.has(SCon{char, tail}, SCon{first, more}, has(SCon{first, more}, Names.Leaf{key, under}),
            junk.has(SCon{first, more}, Names.Leaf{key, under}, {==}, {==}))
        case Names.Fork{+here, +no, +yes}:
          kept.has(SCon{char, tail}, SCon{first, more}, has(SCon{first, more}, Names.Fork{here, no, yes}),
            junk.has(SCon{first, more}, Names.Fork{here, no, yes}, {==}, {==}))

# `add` answers whether the name was there, and its set has it and what it had
def add.spec(
  +set: Names.Names,
  +name: String
) -> {Names.add(set, name) == (has(name, set), with(name, set)) : Names.Added()}:
  add.is(name, set, [])
