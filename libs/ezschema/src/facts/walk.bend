# src/facts/walk: what a walk takes of a text's octets (../walk.bend), for a
# proof outside this package to import. Those marked `LAW:` are guarantees;
# the rest, and everything under walk/, are their lemmas, which may change in
# any release.
import Base
import ezjson@1.15.0.0/main.bend as Ezjson
import ezjson@1.15.0.0/src/octets.bend as Octets
import ezjson@1.15.0.0/src/read.bend as Read
import ezjson@1.15.0.0/src/utf8.bend as Utf8
import ezjson@1.15.0.0/src/value.bend as Value
import ezjson@1.15.0.0/src/facts/octets.bend as Facts
import ezjson@1.15.0.0/src/facts/octets/held.bend as Held
import ./defs/walked.bend as Walked
import ../flat.bend as Flat
import ./flat.bend as FlatFacts
import ./quickflat.bend as Loops
import ../check.bend as Check
import ../declared.bend as Declared
import ./bools.bend as Bools
import ../quick.bend as Quick
import ../shape.bend as S
import ../walk.bend as Walk
import ./walk/follow.bend as M
import ./walk/induct.bend as I
import ./walk/members.bend as Mem
import ./walk/reader.bend as R
import ./walk/shapes.bend as Sh
import ./walk/words.bend as W

# --- what a walk of a whole text says ---

# a value that was taken: the text reads to a JSON value that stands for it
def Stands(+tree: Held.Tree, +shape: S.Shape, +len: U32, got: Maybe<&2, S.Of(shape)>) -> Type:  # noqa: L001
  match got:
    case Some{+value}:
      &json: Value.Json -> Sh.Reads(shape, json, value) & {Walked.closed(shape, json) == True{} : Bool} &
        {R.over(Read.idle(Read.Start{}, []), R.view(tree, U32.to_nat(len), 0)) == Some{json}
          : Maybe<&2, Value.Json>}
    case None{}:
      Unit

# the words come back, and what was taken stands for the text
def Says(+tree: Held.Tree, +shape: S.Shape, +len: U32, took: Walk.Took<S.Of(shape)>) -> Type:  # noqa: L001
  match took:
    case Walk.Took{words, got}:
      {words == Held.held(tree) : Array<U32>} & Stands(tree, shape, len, got)

# after the value: nothing but blanks, or the text was not all of it
def ended_says(  # noqa: L001,S009 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +len: U32,
  +l: Nat,
  +a: U32,
  +value: S.Of(shape),
  +json: Value.Json,
  reads: Sh.Reads(shape, json, value),
  closed: {Walked.closed(shape, json) == True{} : Bool},
  chain: @stops: W.Stops(R.view(tree, l, a)) ->{R.over(Read.idle(Read.Start{}, []),  # noqa: S003
    R.view(tree, U32.to_nat(len), 0))
    == R.over(Read.put(json, Read.Start{}, []), R.view(tree, l, a)) : Maybe<&2, Value.Json>},
  seen: Walk.Seen,
  blanked: R.Blanked(tree, l, a, Read.Root{json}, [], seen),
  stops: Mem.Ends(tree, seen) -> W.Stops(R.view(tree, l, a))
) -> Says(tree, shape, len, Walk.done.at(S.Of(shape), seen, value)):
  match seen:
    case Walk.Seen{words, 0n, +at, octet}:
      (same, p) = blanked
      (_, onward) = p
      (same, (json, (reads, (closed,
        Equal.trans(Maybe<&2, Value.Json>,
          R.over(Read.idle(Read.Start{}, []), R.view(tree, U32.to_nat(len), 0)),
          R.over(Read.put(json, Read.Start{}, []), R.view(tree, l, a)), Some{json}, chain(stops(Unit{})),
          onward)))))
    case Walk.Seen{words, 1n+left, +at, octet}:
      (same, _) = blanked
      (same, Unit{})

# done says
def done_says(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +len: U32,
  out: Walk.Out<S.Of(shape)>,
  done: M.Done(S.Of(shape), tree, out, v => l => a => M.TopSpec(tree, shape, U32.to_nat(len), 0, v, l,  # noqa: S003
    a))
) -> Says(tree, shape, len, Walk.done(S.Of(shape), out)):
  match out:
    case Walk.Out{Walk.Cur{words, +l, +a}, None{}}:
      (same, _) = done
      (same, Unit{})
    case Walk.Out{Walk.Cur{words, +l, +a}, Some{+value}}:
      (same, spec) = done
      (+json, p) = spec
      (reads, p2) = p
      (closed, chain) = p2
      %Equal.sym(Array<U32>, words, Held.held(tree), same) :
        Says(tree, shape, len, Walk.done.at(S.Of(shape), Walk.next(Walk.Cur{_, l, a}), value))
      ended_says(tree, shape, len, l, a, value, json, reads, closed, chain,
        Walk.next(Walk.Cur{Held.held(tree), l, a}), R.next_blanked(tree, l, a, Read.Root{json}, []),
        ends => Mem.stops_back(tree, l, a, ends))

# says
def says(  # noqa: L001 only proofs read it
  +tree: Held.Tree,
  +shape: S.Shape,
  +len: U32,
  proper: {Declared.proper(shape) == True{} : Bool}
) -> Says(tree, shape, len, Walk.read.on(True{}, shape, len, Held.held(tree))):
  done_says(tree, shape, len,
    Walk.walk(Nat.add(64n, U32.to_nat(len)), Walk.Top{shape, Walk.Cur{Held.held(tree), U32.to_nat(len), 0}}),
    I.follows(Nat.add(64n, U32.to_nat(len)), Walk.Top{shape, Walk.Cur{Held.held(tree), U32.to_nat(len), 0}}, tree,
      ({==}, proper)))

# --- the guarantees ---

# the words a walk gave back
def words_of(-A: Data, took: Walk.Took<A>) -> Array<U32>:  # noqa: L001 only proofs read it
  match took:
    case Walk.Took{words, _}:
      words

# whether it took a value
def took(-A: Data, read: Walk.Took<A>) -> Bool:  # noqa: L001 only proofs read it
  match read:
    case Walk.Took{_, Some{_}}:
      True{}
    case Walk.Took{_, None{}}:
      False{}

# said words
def said_words(
  +tree: Held.Tree,
  +shape: S.Shape,
  +len: U32,
  -left: Array<U32>,
  got: Maybe<&2, S.Of(shape)>,
  said: Says(tree, shape, len, Walk.Took{left, got})
) -> {left == Held.held(tree) : Array<U32>}:
  (same, _) = said
  same

# left at, by the cases
def left_at(
  proper: Bool,
  +shape: S.Shape,
  +e: {Declared.proper(shape) == proper : Bool},
  +tree: Held.Tree,
  +len: U32,
  -left: Array<U32>,
  got: Maybe<&2, S.Of(shape)>,
  walked: {Walk.read.on(proper, shape, len, Held.held(tree))  # noqa: S003
    == Walk.Took{left, got} : Walk.Took<S.Of(shape)>}
) -> {left == Held.held(tree) : Array<U32>}:
  match proper:
    case True{}:
      said_words(tree, shape, len, left, got,
        %walked : Says(tree, shape, len, _)
        says(tree, shape, len, e))
    case False{}:
      Equal.cong(Walk.Took<S.Of(shape)>, Array<U32>, t => words_of(S.Of(shape), t), Walk.Took{left, got},
        Walk.Took{Held.held(tree), None{}},
        Equal.sym(Walk.Took<S.Of(shape)>, Walk.Took{Held.held(tree), None{}}, Walk.Took{left, got}, walked))

# leaves of
def leaves_of(
  +tree: Held.Tree,
  +shape: S.Shape,
  +len: U32,
  -words: Array<U32>,
  -left: Array<U32>,
  got: Maybe<&2, S.Of(shape)>,
  +same: {Held.held(tree) == words : Array<U32>},
  walked: {Walk.read(shape, len, words) == Walk.Took{left, got} : Walk.Took<S.Of(shape)>}
) -> {left == words : Array<U32>}:
  %same : {left == _ : Array<U32>}
  left_at(Declared.proper(shape), shape, {==}, tree, len, left, got,
    %Equal.sym(Array<U32>, Held.held(tree), words, same) :
      {Walk.read.on(Declared.proper(shape), shape, len, _) == Walk.Took{left, got} : Walk.Took<S.Of(shape)>}
    walked)

def walk_leaves_words.held(
  +shape: S.Shape,
  +len: U32,
  -words: Array<U32>,
  -left: Array<U32>,
  got: Maybe<&2, S.Of(shape)>,
  held: Held.Held(words),
  walked: {Walk.read(shape, len, words) == Walk.Took{left, got} : Walk.Took<S.Of(shape)>}
) -> {left == words : Array<U32>}:
  (tree, same) = held
  leaves_of(tree, shape, len, words, left, got, same, walked)

# LAW: the walk gives the octets back as they were
law walk_leaves_words:
  for +shape: S.Shape
  for +len: U32
  for words: Array<U32>
  for left: Array<U32>
  for got: Maybe<&2, S.Of(shape)>
  for walked: {Walk.read(shape, len, words) == Walk.Took{left, got} : Walk.Took<S.Of(shape)>}
  {left == words : Array<U32>}

# by the walk following the reader, whatever it takes
def walk_leaves_words(shape, len, words, left, got, walked):
  walk_leaves_words.held(shape, len, words, left, got, Held.is_held(words), walked)

# the text parses to the value that stands for what was taken
def parsed(
  +tree: Held.Tree,
  +len: U32,
  +json: Value.Json,
  run: {R.over(Read.idle(Read.Start{}, []), R.view(tree, U32.to_nat(len), 0))  # noqa: S003
    == Some{json} : Maybe<&2, Value.Json>}
) -> {Ezjson.parse_octets(len, Held.held(tree)) == Some{json} : Maybe<&2, Value.Json>}:
  +octets = {R.view(tree, U32.to_nat(len), 0) : List<&2, U32>}
  Equal.trans(Maybe<&2, Value.Json>, Ezjson.parse_octets(len, Held.held(tree)),
    Ezjson.parse(Utf8.text(Octets.octets(len, Held.held(tree)))), Some{json},
    Facts.octets_read(len, Held.held(tree)),
    %Held.octets_same(tree, len) : {Ezjson.parse(Utf8.text(_)) == Some{json} : Maybe<&2, Value.Json>}
    Equal.trans(Maybe<&2, Value.Json>, Ezjson.parse(Utf8.text(octets)),
      Read.run(Utf8.text(octets), Read.idle(Read.Start{}, [])), Some{json}, Facts.parse_runs(Utf8.text(octets)), run))

# and the reading of that value is what the walk took
def read_back(
  +shape: S.Shape,
  +way: List<&2, Value.Json>,
  +json: Value.Json,
  +value: S.Of(shape),
  proper: {Declared.proper(shape) == True{} : Bool},
  reads: Sh.Reads(shape, json, value),
  closed: {Walked.closed(shape, json) == True{} : Bool}
) -> {Walked.reading(shape, way, Some{json}) == Some{value} : Maybe<&2, S.Of(shape)>}:
  %Equal.sym(Bool, Walked.closed(shape, json), True{}, closed) :
    {Walked.of(_, shape, way, json) == Some{value} : Maybe<&2, S.Of(shape)>}
  +at = {[Check.At{way, json}] : List<&2, Check.At>}
  +by = {Quick.read.by(Declared.proper(shape), shape, [json]) : Maybe<&2, List<&2, S.Of(shape)>>}
  %Equal.sym(Maybe<&2, List<&2, S.Of(shape)>>, Quick.by.loop(Declared.proper(shape), shape, [json]), by,
      Loops.by_same(Declared.proper(shape), shape, [json])) :
    {Walked.good(S.Of(shape), Quick.else(S.Of(shape), Quick.first(S.Of(shape), _),
        _u => Check.first(S.Of(shape), Flat.read(shape, at)))) == Some{value} : Maybe<&2, S.Of(shape)>}
  %Equal.sym(Check.Read<List<&2, S.Of(shape)>>, Flat.read(shape, at), Check.read(shape, at),
      FlatFacts.read_same(shape, at)) :
    {Walked.good(S.Of(shape), Quick.else(S.Of(shape),
        Quick.first(S.Of(shape), Quick.read.by(Declared.proper(shape), shape, [json])),
        _u => Check.first(S.Of(shape), _))) == Some{value} : Maybe<&2, S.Of(shape)>}
  %Equal.sym(Bool, Declared.proper(shape), True{}, proper) :
    {Walked.good(S.Of(shape), Quick.else(S.Of(shape),
        Quick.first(S.Of(shape), Quick.read.by(_, shape, [json])),
        _u => Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}])))) == Some{value}
      : Maybe<&2, S.Of(shape)>}
  %Equal.sym(Maybe<&2, List<&2, S.Of(shape)>>, Quick.read.turns(shape, [json], shape), Some{[value]},
      Sh.reads_alone(shape, json, value, reads)) :
    {Walked.good(S.Of(shape), Quick.else(S.Of(shape), Quick.first(S.Of(shape), _),
        _u => Check.first(S.Of(shape), Check.read(shape, [Check.At{way, json}])))) == Some{value}
      : Maybe<&2, S.Of(shape)>}
  {==}

# said reading
def said_reading(
  +tree: Held.Tree,
  +shape: S.Shape,
  +len: U32,
  +way: List<&2, Value.Json>,
  -left: Array<U32>,
  +value: S.Of(shape),
  proper: {Declared.proper(shape) == True{} : Bool},
  said: Says(tree, shape, len, Walk.Took{left, Some{value}})
) -> {Walked.reading(shape, way, Ezjson.parse_octets(len, Held.held(tree))) == Some{value} : Maybe<&2,
  S.Of(shape)>}:
  (_, stands) = said
  (+json, p) = stands
  (reads, p2) = p
  (closed, run) = p2
  %Equal.sym(Maybe<&2, Value.Json>, Ezjson.parse_octets(len, Held.held(tree)), Some{json},
      parsed(tree, len, json, run)) :
    {Walked.reading(shape, way, _) == Some{value} : Maybe<&2, S.Of(shape)>}
  read_back(shape, way, json, value, proper, reads, closed)

# reading at, by the cases
def reading_at(
  proper: Bool,
  +shape: S.Shape,
  +e: {Declared.proper(shape) == proper : Bool},
  +tree: Held.Tree,
  +len: U32,
  +way: List<&2, Value.Json>,
  -left: Array<U32>,
  +value: S.Of(shape),
  walked: {Walk.read.on(proper, shape, len, Held.held(tree))  # noqa: S003
    == Walk.Took{left, Some{value}} : Walk.Took<S.Of(shape)>}
) -> {Walked.reading(shape, way, Ezjson.parse_octets(len, Held.held(tree))) == Some{value} : Maybe<&2,
  S.Of(shape)>}:
  match proper:
    case True{}:
      said_reading(tree, shape, len, way, left, value, e,
        %walked : Says(tree, shape, len, _)
        says(tree, shape, len, e))
    case False{}:
      Empty.absurd({Walked.reading(shape, way, Ezjson.parse_octets(len, Held.held(tree))) == Some{value}
        : Maybe<&2, S.Of(shape)>}, Bools.impossible(
        Equal.cong(Walk.Took<S.Of(shape)>, Bool, t => took(S.Of(shape), t), Walk.Took{Held.held(tree), None{}},
          Walk.Took{left, Some{value}}, walked)))

# reading of
def reading_of(
  +tree: Held.Tree,
  +shape: S.Shape,
  +len: U32,
  -words: Array<U32>,
  +way: List<&2, Value.Json>,
  -left: Array<U32>,
  +value: S.Of(shape),
  +same: {Held.held(tree) == words : Array<U32>},
  walked: {Walk.read(shape, len, words) == Walk.Took{left, Some{value}} : Walk.Took<S.Of(shape)>}
) -> {Walked.reading(shape, way, Ezjson.parse_octets(len, words)) == Some{value} : Maybe<&2,
  S.Of(shape)>}:
  %same : {Walked.reading(shape, way, Ezjson.parse_octets(len, _)) == Some{value} : Maybe<&2, S.Of(shape)>}
  reading_at(Declared.proper(shape), shape, {==}, tree, len, way, left, value,
    %Equal.sym(Array<U32>, Held.held(tree), words, same) :
      {Walk.read.on(Declared.proper(shape), shape, len, _) == Walk.Took{left, Some{value}} : Walk.Took<S.Of(shape)>}
    walked)

def walked_is_reading.held(
  +shape: S.Shape,
  +len: U32,
  -words: Array<U32>,
  +way: List<&2, Value.Json>,
  -left: Array<U32>,
  +value: S.Of(shape),
  held: Held.Held(words),
  walked: {Walk.read(shape, len, words) == Walk.Took{left, Some{value}} : Walk.Took<S.Of(shape)>}
) -> {Walked.reading(shape, way, Ezjson.parse_octets(len, words)) == Some{value} : Maybe<&2,
  S.Of(shape)>}:
  (tree, same) = held
  reading_of(tree, shape, len, words, way, left, value, same, walked)

# LAW: what the walk takes is what the reading of the parsed text gives
law walked_is_reading:
  for +shape: S.Shape
  for +len: U32
  for words: Array<U32>
  for way: List<&2, Value.Json>
  for left: Array<U32>
  for +value: S.Of(shape)
  for walked: {Walk.read(shape, len, words) == Walk.Took{left, Some{value}} : Walk.Took<S.Of(shape)>}
  {Walked.reading(shape, way, Ezjson.parse_octets(len, words)) == Some{value} : Maybe<&2, S.Of(shape)>}

# by the walk following the reader, and what it took read back
def walked_is_reading(shape, len, words, way, left, value, walked):
  walked_is_reading.held(shape, len, words, way, left, value, Held.is_held(words), walked)
