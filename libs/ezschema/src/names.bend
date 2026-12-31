# A set of names, to find one that comes twice among as many as a client likes
# to send: adding a name takes time by its length, whatever is in the set.
#
# A name that parts from no other is kept as it is, and a character that all the
# names here share is kept as it is too. Where names part, the next character of
# each is looked up by its bits. `add` is a loop: it keeps the way back up in a
# list, and `plug` puts the set together along it.
import Base

# what is left of the names that come this far (`Tip`, `Rest`, `Node`), and
# under a `Node`, what comes next: none, one character (`One`), or several by
# their bits (`Leaf`, `Fork`)
type Names is Data:
  Tip{}
  Rest{rest: String}
  Node{end: Bool, next: Names}
  One{char: Char, under: Names}
  Leaf{key: List<&2, Bool>, under: Names}
  Fork{here: Names, no: Names, yes: Names}

# a step of the way back up
type Step is Data:
  Above{end: Bool}
  Single{char: Char}
  Keyed{key: List<&2, Bool>}
  Here{no: Names, yes: Names}
  Side{yes: Bool, here: Names, other: Names}

# where a name goes on, and the way back up from there
type Found is Data:
  Found{set: Names, trail: List<&2, Step>}

# whether a name was there, and the set with it
def Added() -> Data:
  Sigma<&2, &2, Bool, _ => Names>

# the bits of a word, before these
def bits.go(n: Nat, word: Word(n), more: List<&2, Bool>) -> List<&2, Bool>:
  match n:
    case 0n:
      more
    case 1n+pp:
      match word:
        case WCon{bit, tail}:
          bits.go(pp, tail, bit <> more)

# the bits of a character
def bits(char: Char) -> List<&2, Bool>:
  match char:
    case Chr{U32{word}}:
      bits.go(32n, word, [])

# whether two lists of bits are the same
def same(one: List<&2, Bool>, two: List<&2, Bool>) -> Bool:
  match one two:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      Bool.and(Bool.not(Bool.xor(x, y)), same(xs, ys))
    case _ _:
      False{}

# a fork with this set on one side
def side(yes: Bool, here: Names, set: Names, other: Names) -> Names:
  match yes:
    case True{}:
      Fork{here, other, set}
    case False{}:
      Fork{here, set, other}

# one step back up
def under(step: Step, set: Names) -> Names:
  match step:
    case Above{end}:
      Node{end, set}
    case Single{char}:
      One{char, set}
    case Keyed{key}:
      Leaf{key, set}
    case Here{no, yes}:
      Fork{set, no, yes}
    case Side{yes, here, other}:
      side(yes, here, set, other)

# the set, put together along the way back up
def plug(trail: List<&2, Step>, set: Names) -> Names:
  match trail:
    case Nil{}:
      set
    case Con{step, more}:
      plug(more, under(step, set))

# two keys that part, at a place that is new for the second: what is under the
# first stays, and the second goes on from there
def apart(
  one: List<&2, Bool>,
  +set: Names,
  two: List<&2, Bool>,
  trail: List<&2, Step>
) -> Found:
  match one two:
    case Nil{} Nil{}:
      Found{Tip{}, trail}
    case Nil{} Con{y, ys}:
      Found{Tip{}, Keyed{ys} <> Side{y, set, Tip{}} <> trail}
    case Con{+x, xs} Nil{}:
      +xs = xs
      Found{Tip{}, Here{Bool.pick(Names, x, Tip{}, Leaf{xs, set}), Bool.pick(Names, x, Leaf{xs, set}, Tip{})} <> trail}
    case Con{False{}, xs} Con{False{}, ys}:
      apart(xs, set, ys, Side{False{}, Tip{}, Tip{}} <> trail)
    case Con{True{}, xs} Con{True{}, ys}:
      apart(xs, set, ys, Side{True{}, Tip{}, Tip{}} <> trail)
    case Con{False{}, xs} Con{True{}, ys}:
      Found{Tip{}, Keyed{ys} <> Side{True{}, Tip{}, Leaf{xs, set}} <> trail}
    case Con{True{}, xs} Con{False{}, ys}:
      Found{Tip{}, Keyed{ys} <> Side{False{}, Tip{}, Leaf{xs, set}} <> trail}

# a leaf met: the same key goes on under it, another parts from it
def met(
  hit: Bool,
  +key: List<&2, Bool>,
  set: Names,
  sought: List<&2, Bool>,
  trail: List<&2, Step>
) -> Found:
  match hit:
    case True{}:
      Found{set, Keyed{key} <> trail}
    case False{}:
      apart(key, set, sought, trail)

# where a key goes on in what comes next, with the way back up
def seek(set: Names, +key: List<&2, Bool>, trail: List<&2, Step>) -> Found:
  match set:
    case Leaf{+other, under}:
      met(same(other, key), other, under, key, trail)
    case Fork{here, no, yes}:
      match key:
        case Nil{}:
          Found{here, Here{no, yes} <> trail}
        case Con{True{}, more}:
          seek(yes, more, Side{True{}, here, no} <> trail)
        case Con{False{}, more}:
          seek(no, more, Side{False{}, here, yes} <> trail)
    case _:
      Found{Tip{}, Keyed{key} <> trail}

# the one character that comes next met: the same goes on under it, another
# parts from it
def lone(
  hit: Bool,
  +old: Char,
  set: Names,
  sought: Char,
  trail: List<&2, Step>
) -> Found:
  match hit:
    case True{}:
      Found{set, Single{old} <> trail}
    case False{}:
      apart(bits(old), set, bits(sought), trail)

# where a character goes on in what comes next, with the way back up
def follow(next: Names, +char: Char, trail: List<&2, Step>) -> Found:
  match next:
    case Tip{}:
      Found{Tip{}, Single{char} <> trail}
    case One{+old, under}:
      lone(Char.is_eq(old, char), old, under, char, trail)
    case next:
      seek(next, bits(char), trail)

# one character on from a name's place
def step(set: Names, char: Char, trail: List<&2, Step>) -> Found:
  match set:
    case Rest{rest}:
      match rest:
        case SNil{}:
          follow(Tip{}, char, Above{True{}} <> trail)
        case SCon{next, tail}:
          follow(One{next, Rest{tail}}, char, Above{False{}} <> trail)
    case Node{end, next}:
      follow(next, char, Above{end} <> trail)
    case _:
      Found{set, trail}

# the name ends here
def ended(set: Names, trail: List<&2, Step>) -> Added():
  match set:
    case Rest{rest}:
      match rest:
        case SNil{}:
          (True{}, plug(trail, Rest{SNil{}}))
        case SCon{next, tail}:
          (False{}, plug(trail, Node{True{}, One{next, Rest{tail}}}))
    case Node{end, next}:
      (end, plug(trail, Node{True{}, next}))
    case _:
      (False{}, plug(trail, Rest{SNil{}}))

# a name from a place in the set on
def add.at(name: String, at: Found) -> Added():
  match name at:
    case SNil{} Found{set, trail}:
      ended(set, trail)
    case SCon{+char, tail} Found{set, trail}:
      match set:
        case Rest{rest}:
          add.at(tail, step(Rest{rest}, char, trail))
        case Node{end, next}:
          add.at(tail, step(Node{end, next}, char, trail))
        case _:
          (False{}, plug(trail, Rest{SCon{char, tail}}))

# whether a name is in a set, and the set with it
def add(set: Names, name: String) -> Added():
  add.at(name, Found{set, Nil{}})
