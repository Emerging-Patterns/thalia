# A strict record that the walk took, with no member skipped, is what the
# reading of the parsed text gives for one.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ../../check.bend as Check
import ../../declared.bend as Declared
import ../../quick.bend as Quick
import ../../shape.bend as S
import ../bools.bend as Bools
import ../text.bend as Text
import ../turns.bend as Turns
import ../defs/walked.bend as Walked
import ./shapes.bend as Sh

# a name that is the first of some that are among others, or one of the rest
def among.on(
  same: Bool,
  +first: String,
  +more: List<&2, String>,
  +names: List<&2, String>,
  +name: String,
  +eq: {String.eq(name, first) == same : Bool},
  +head: {Declared.has(first, names) == True{} : Bool},
  +had: {Declared.has(name, first <> more) == True{} : Bool},
  later: {Declared.has(name, more) == True{} : Bool} -> {Declared.has(name, names) == True{} : Bool}
) -> {Declared.has(name, names) == True{} : Bool}:
  match same:
    case True{}:
      Equal.trans(Bool, Declared.has(name, names), Declared.has(first, names), True{},
        Equal.cong(String, Bool, xx => Declared.has(xx, names), name, first,
          Text.text_equal(name, first, eq)),
        head)
    case False{}:
      later(Equal.trans(Bool, Declared.has(name, more),
        Bool.or(String.eq(name, first), Declared.has(name, more)), True{},
        Equal.sym(Bool, Bool.or(String.eq(name, first), Declared.has(name, more)),
          Declared.has(name, more),
          Equal.cong(Bool, Bool, xx => Bool.or(xx, Declared.has(name, more)),
            String.eq(name, first), False{}, eq)),
        had))

# a name that is one of some, which are all among others, is among those
def among(
  some: List<&2, String>,
  +names: List<&2, String>,
  +name: String,
  +all: {Sh.within(some, names) == True{} : Bool},
  +had: {Declared.has(name, some) == True{} : Bool}
) -> {Declared.has(name, names) == True{} : Bool}:
  match some:
    case Nil{}:
      Empty.absurd({Declared.has(name, names) == True{} : Bool},
        Bools.impossible(had))
    case Con{+first, +more}:
      among.on(String.eq(name, first), first, more, names, name, {==},
        Bools.left(Declared.has(first, names), Sh.within(more, names), all), had,
        in => among(more, names, name,
          Bools.right(Declared.has(first, names), Sh.within(more, names), all), in))

# the rest of some with one taken out, by whether the first is that one
def without_within.on(
  same: Bool,
  +first: String,
  +more: List<&2, String>,
  +names: List<&2, String>,
  +name: String,
  +all: {Sh.within(first <> more, names) == True{} : Bool},
  others: {Sh.within(Walked.without(name, more), names) == True{} : Bool}
) -> {Sh.within(Bool.pick(List<&2, String>, same, more, first <> Walked.without(name, more)), names)
  == True{} : Bool}:
  match same:
    case True{}:
      Bools.right(Declared.has(first, names), Sh.within(more, names), all)
    case False{}:
      Bools.both(Declared.has(first, names), Sh.within(Walked.without(name, more), names),
        Bools.left(Declared.has(first, names), Sh.within(more, names), all), others)

# names that are among others still are with one of them taken out
def without_within(
  some: List<&2, String>,
  +names: List<&2, String>,
  +name: String,
  +all: {Sh.within(some, names) == True{} : Bool}
) -> {Sh.within(Walked.without(name, some), names) == True{} : Bool}:
  match some:
    case Nil{}:
      {==}
    case Con{+first, +more}:
      without_within.on(String.eq(first, name), first, more, names, name, all,
        without_within(more, names, name,
          Bools.right(Declared.has(first, names), Sh.within(more, names), all)))

# members that each have a name of some, none twice, are all known by names
# that those are among
def only_known(
  ms: List<&2, Sh.Mem>,
  +some: List<&2, String>,
  +names: List<&2, String>,
  +all: {Sh.within(some, names) == True{} : Bool},
  +only: {Walked.only(Sh.chain(ms), some) == True{} : Bool}
) -> {Check.known.in(Sh.chain(ms), names) == True{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Sh.Mem{+key, +val}, +more}:
      +rest = Walked.only(Sh.chain(more), Walked.without(key, some))
      Bools.both(Declared.has(key, names), Check.known.in(Sh.chain(more), names),
        among(some, names, key, all, Bools.left(Declared.has(key, some), rest, only)),
        only_known(more, Walked.without(key, some), names,
          without_within(some, names, key, all),
          Bools.right(Declared.has(key, some), rest, only)))

# what is read in turns of a strict record is what is read of it
def turns_read(
  +of: S.Shape,
  values: List<&2, Value.Json>,
  +record: S.Shape
) -> {Quick.read.turns(S.Strict{of}, values, record) == Quick.read(S.Strict{of}, values)
  : Maybe<&2, List<&2, S.Of(of)>>}:
  match values:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# a value that reads as a record, with no member of no field, reads as the
# strict record of it
def reads_strict(  # noqa: L001 only proofs read it
  +of: S.Shape,
  +json: Value.Json,
  +value: S.Of(of),
  +proper: {Declared.proper(of) == True{} : Bool},
  +known: {Check.known(json, Declared.names(of)) == True{} : Bool},
  reads: Sh.Reads(of, json, value)
) -> Sh.Reads(S.Strict{of}, json, value):
  +alone = Sh.reads_alone(of, json, value, reads)
  +plain = Equal.trans(Maybe<&2, List<&2, S.Of(of)>>, Quick.read(of, [json]),
    Quick.read.turns(of, [json], of), Some{[value]},
    Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(of, [json], of), Quick.read(of, [json]),
      Turns.turns_same(of, [json], of, proper, Turns.inside_self(Declared.names(of)),
        Equal.cong(Maybe<&2, List<&2, S.Of(of)>>, Bool,
          got => Turns.some(List<&2, S.Of(of)>, got), Quick.read.turns(of, [json], of),
          Some{[value]}, alone))),
    alone)
  +vs =>
    %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read.turns(S.Strict{of}, vs, S.Strict{of}),
        Quick.read(S.Strict{of}, vs), turns_read(of, vs, S.Strict{of})) :
      {Quick.cons(S.Of(of), Quick.when(S.Of(of), Check.known(json, Declared.names(of)),
          Quick.first(S.Of(of), Quick.read(of, [json]))), Quick.read(S.Strict{of}, vs))
        == Quick.cons(S.Of(of), Some{value}, _) : Maybe<&2, List<&2, S.Of(of)>>}
    %Equal.sym(Bool, Check.known(json, Declared.names(of)), True{}, known) :
      {Quick.cons(S.Of(of), Quick.when(S.Of(of), _, Quick.first(S.Of(of), Quick.read(of, [json]))),
          Quick.read(S.Strict{of}, vs))
        == Quick.cons(S.Of(of), Some{value}, Quick.read(S.Strict{of}, vs))
        : Maybe<&2, List<&2, S.Of(of)>>}
    %Equal.sym(Maybe<&2, List<&2, S.Of(of)>>, Quick.read(of, [json]), Some{[value]}, plain) :
      {Quick.cons(S.Of(of), Quick.first(S.Of(of), _), Quick.read(S.Strict{of}, vs))
        == Quick.cons(S.Of(of), Some{value}, Quick.read(S.Strict{of}, vs))
        : Maybe<&2, List<&2, S.Of(of)>>}
    {==}
