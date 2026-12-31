# proofs of laws/RepeatedNamesAreRefused.bend
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import ../laws/RepeatedNamesAreRefused.bend as Laws
import ../src/facts/bools.bend as Bools
import ../src/facts/text.bend as Text
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ../src/shape.bend as S

# nothing after a list
law append_nil:
  for +errors: List<&2, Value.Json>
  {List.append(&2, Value.Json, errors, Nil{}) == errors : List<&2, Value.Json>}

# by induction on errors
def append_nil(errors):
  match errors:
    case Nil{}:
      {==}
    case Con{+one, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, x => one <> x,
        List.append(&2, Value.Json, more, Nil{}), more, append_nil(more))

# lists after one another, however they are taken together
law append_assoc:
  for +one: List<&2, Value.Json>
  for +two: List<&2, Value.Json>
  for +three: List<&2, Value.Json>
  {List.append(&2, Value.Json, one, List.append(&2, Value.Json, two, three))
    == List.append(&2, Value.Json, List.append(&2, Value.Json, one, two), three)
    : List<&2, Value.Json>}

# by induction on one
def append_assoc(one, two, three):
  match one:
    case Nil{}:
      {==}
    case Con{+first, +more}:
      Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>, x => first <> x,
        List.append(&2, Value.Json, more,
          List.append(&2, Value.Json, two, three)),
        List.append(&2, Value.Json, List.append(&2, Value.Json, more, two),
          three), append_assoc(more, two, three))

# the errors of two read together are those of each
law both_errors:
  for -A: Data
  for -B: Data
  for +one: Check.Read<A>
  for +two: Check.Read<B>
  {Check.errors.of(Sigma<&2, &2, A, _ => B>, Check.both(A, B, one, two))
    == List.append(&2, Value.Json, Check.errors.of(A, one),
      Check.errors.of(B, two)) : List<&2, Value.Json>}

# by the cases of one and two
def both_errors(A, B, one, two):
  match one two:
    case Check.Good{_} Check.Good{_}:
      {==}
    case Check.Wrong{+xs} Check.Good{_}:
      Equal.sym(List<&2, Value.Json>,
        List.append(&2, Value.Json, xs, Nil{}), xs, append_nil(xs))
    case Check.Good{_} Check.Wrong{_}:
      {==}
    case Check.Wrong{_} Check.Wrong{_}:
      {==}

# the errors of a list of one value are its own
law one_errors:
  for -A: Data
  for +one: Check.Read<A>
  {Check.errors.of(List<&2, A>, Check.cons(A, one, Check.Good{Nil{}}))
    == Check.errors.of(A, one) : List<&2, Value.Json>}

# by the cases of one
def one_errors(A, one):
  match one:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

# the first of a list is told what the list is
law first_errors:
  for -A: Data
  for +got: Check.Read<List<&2, A>>
  {Check.errors.of(A, Check.first(A, got))
    == Check.errors.of(List<&2, A>, got) : List<&2, Value.Json>}

# by the cases of got
def first_errors(A, got):
  match got:
    case Check.Good{Con{_, _}}:
      {==}
    case Check.Good{Nil{}}:
      {==}
    case Check.Wrong{_}:
      {==}

# whether something was read
def fine(-A: Data, got: Check.Read<A>) -> Bool:
  match got:
    case Check.Good{_}:
      True{}
    case Check.Wrong{_}:
      False{}

# values are read when the first is, and the others
law fine_cons:
  for -A: Data
  for +one: Check.Read<A>
  for +more: Check.Read<List<&2, A>>
  for +hh: {fine(List<&2, A>, Check.cons(A, one, more)) == True{} : Bool}
  {Bool.and(fine(A, one), fine(List<&2, A>, more)) == True{} : Bool}

# by the cases of one and more
def fine_cons(A, one, more, hh):
  match one more:
    case Check.Good{_} Check.Good{_}:
      {==}
    case Check.Wrong{_} Check.Good{_}:
      hh
    case Check.Good{_} Check.Wrong{_}:
      hh
    case Check.Wrong{_} Check.Wrong{_}:
      hh

# and so are two
law fine_both:
  for -A: Data
  for -B: Data
  for +one: Check.Read<A>
  for +two: Check.Read<B>
  for +hh: {fine(Sigma<&2, &2, A, _ => B>, Check.both(A, B, one, two)) == True{}
    : Bool}
  {Bool.and(fine(A, one), fine(B, two)) == True{} : Bool}

# by the cases of one and two
def fine_both(A, B, one, two, hh):
  match one two:
    case Check.Good{_} Check.Good{_}:
      {==}
    case Check.Wrong{_} Check.Good{_}:
      hh
    case Check.Good{_} Check.Wrong{_}:
      hh
    case Check.Wrong{_} Check.Wrong{_}:
      hh

# and there were none
law fine_silent:
  for -A: Data
  for +errors: List<&2, Value.Json>
  for +got: Check.Read<A>
  for +hh: {fine(A, Check.after(A, errors, got)) == True{} : Bool}
  {errors == Nil{} : List<&2, Value.Json>}

# by the cases of errors and got
def fine_silent(A, errors, got, hh):
  match errors got:
    case Nil{} Check.Good{_}:
      {==}
    case Nil{} Check.Wrong{_}:
      {==}
    case Con{+x, +xs} Check.Good{_}:
      Empty.absurd({x <> xs == Nil{} : List<&2, Value.Json>},
        Bools.impossible(hh))
    case Con{+x, +xs} Check.Wrong{_}:
      Empty.absurd({x <> xs == Nil{} : List<&2, Value.Json>},
        Bools.impossible(hh))

# a list that the first of was read, was read
law fine_first:
  for -A: Data
  for +got: Check.Read<List<&2, A>>
  for +hh: {fine(A, Check.first(A, got)) == True{} : Bool}
  {fine(List<&2, A>, got) == True{} : Bool}

# by the cases of got
def fine_first(A, got, hh):
  match got:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      hh

# nothing is told of a name only when it has no second member
law twice_none:
  for +way: List<&2, Value.Json>
  for +got: Maybe<&2, Value.Json>
  for +hh: {Check.twice(way, got) == Nil{} : List<&2, Value.Json>}
  {got == None{} : Maybe<&2, Value.Json>}

# whether a list has something
def filled(errors: List<&2, Value.Json>) -> Bool:
  match errors:
    case Nil{}:
      False{}
    case _:
      True{}

# by the cases of got
def twice_none(way, got, hh):
  match got:
    case None{}:
      {==}
    case Some{+value}:
      Empty.absurd({Some{value} == None{} : Maybe<&2, Value.Json>},
        Bools.impossible(Equal.sym(Bool, True{}, False{},
          Equal.cong(List<&2, Value.Json>, Bool, x => filled(x),
            Check.twice(way, Some{value}), Nil{}, hh))))

# a name that a record has, past its first field, is that one or a later one
law later:
  for +same: Bool
  for +name: String
  for +next: String
  for +names: List<&2, String>
  for +as_same: {String.eq(name, next) == same : Bool}
  for +declared: {Declared.has(name, next <> names) == True{} : Bool}
  for +not: {same == False{} : Bool}
  {Declared.has(name, names) == True{} : Bool}

# by the cases of same
def later(same, name, next, names, as_same, declared, not):
  match same:
    case True{}:
      Empty.absurd({Declared.has(name, names) == True{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, not)))
    case False{}:
      Equal.trans(Bool, Declared.has(name, names),
        Bool.or(String.eq(name, next), Declared.has(name, names)), True{},
        Equal.cong(Bool, Bool, x => Bool.or(x, Declared.has(name, names)),
          False{}, String.eq(name, next),
          Equal.sym(Bool, String.eq(name, next), False{}, as_same)), declared)

# a row that was read had not its own name twice, once it is named whether the
# name looked for is its own; a later field's by the rest
law row_once:
  for +same: Bool
  for +next: String
  for +name: String
  for +names: List<&2, String>
  for +way: List<&2, Value.Json>
  for +members: Value.Json
  for +as_same: {String.eq(name, next) == same : Bool}
  for +declared: {Declared.has(name, next <> names) == True{} : Bool}
  for +own: {Check.repeated(Value.JStr{next} <> way, Value.JObj{members}, next)
    == Nil{} : List<&2, Value.Json>}
  for ih: @d: {Declared.has(name, names) == True{} : Bool} ->
    {Check.second(members, name) == None{} : Maybe<&2, Value.Json>}
  {Check.second(members, name) == None{} : Maybe<&2, Value.Json>}

# by the cases of same, with twice_none and later
def row_once(same, next, name, names, way, members, as_same, declared, own, ih):
  match same:
    case True{}:
      %Equal.sym(String, name, next, Text.text_equal(name, next, as_same)) :
        {Check.second(members, _) == None{} : Maybe<&2, Value.Json>}
      twice_none(Value.JStr{next} <> way, Check.second(members, next), own)
    case False{}:
      ih(later(False{}, name, next, names, as_same, declared, {==}))

# what was read had none of its shape's names twice
law fine_once:
  for +shape: S.Shape
  for +way: List<&2, Value.Json>
  for +members: Value.Json
  for +name: String
  for +declared: {Declared.has(name, Declared.names(shape)) == True{} : Bool}
  for +hh: {fine(List<&2, S.Of(shape)>,
    Check.read(shape, [Check.At{way, Value.JObj{members}}])) == True{} : Bool}
  {Check.second(members, name) == None{} : Maybe<&2, Value.Json>}

# by induction on shape, with row_once
def fine_once(shape, way, members, name, declared, hh):
  match shape:
    case S.Row{+next, _, +presence, +of, +rest}:
      +at = {Check.At{way, Value.JObj{members}} : Check.At}
      +to = {Value.JStr{next} <> way : List<&2, Value.Json>}
      +got = {Check.member(Value.JObj{members}, next) : Maybe<&2, Value.Json>}
      +twice = {Check.repeated(to, Value.JObj{members}, next)
        : List<&2, Value.Json>}
      +own = {Check.own(S.Of(of), presence, to, got, at,
        Check.read(of, Check.given(S.sent(presence, of), to, got)))
        : Check.Read<S.Held(presence, S.Of(of))>}
      +one = {Check.after(S.Held(presence, S.Of(of)), twice, own)
        : Check.Read<S.Held(presence, S.Of(of))>}
      +after = {Check.first(S.Of(rest), Check.read(rest, [at]))
        : Check.Read<S.Of(rest)>}
      +pair = {Check.both(S.Held(presence, S.Of(of)), S.Of(rest), one, after)
        : Check.Read<Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>>}
      +here = fine_both(S.Held(presence, S.Of(of)), S.Of(rest), one, after,
        Bools.left(fine(Sigma<&2, &2, S.Held(presence, S.Of(of)),
          _ => S.Of(rest)>, pair), True{},
          fine_cons(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
            pair, Check.Good{Nil{}}, hh)))
      +clean = fine_silent(S.Held(presence, S.Of(of)), twice, own,
        Bools.left(fine(S.Held(presence, S.Of(of)), one),
          fine(S.Of(rest), after), here))
      +below = fine_first(S.Of(rest), Check.read(rest, [at]),
        Bools.right(fine(S.Held(presence, S.Of(of)), one),
          fine(S.Of(rest), after), here))
      row_once(String.eq(name, next), next, name, Declared.names(rest), way,
        members, {==}, declared, clean,
        d => fine_once(rest, way, members, name, d, below))
    case S.Str{}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.One{_}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Formed{_}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Whole{_, _}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Signed{_, _}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Dec{}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Flag{}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Many{_}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Opt{_}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Named{_, _}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Strict{_}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Dict{_}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Obj{}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.Any{}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))
    case S.End{}:
      Empty.absurd({Check.second(members, name) == None{}
        : Maybe<&2, Value.Json>}, Bools.impossible(declared))

def Laws.read_once(shape, way, members, values, name, declared, good):
  fine_once(shape, way, members, name, declared, Equal.cong(
    Check.Read<List<&2, S.Of(shape)>>, Bool,
    x => fine(List<&2, S.Of(shape)>, x),
    Check.read(shape, [Check.At{way, Value.JObj{members}}]),
    Check.Good{values}, good))

# --- what is told ---

# what is told on the way to a value comes before what it is wrong of
law after_errors:
  for -A: Data
  for +errors: List<&2, Value.Json>
  for +got: Check.Read<A>
  {Check.errors.of(A, Check.after(A, errors, got))
    == List.append(&2, Value.Json, errors, Check.errors.of(A, got))
    : List<&2, Value.Json>}

# by the cases of errors and got
def after_errors(A, errors, got):
  match errors got:
    case Nil{} Check.Good{_}:
      {==}
    case Nil{} Check.Wrong{_}:
      {==}
    case Con{+x, +xs} Check.Good{_}:
      Equal.sym(List<&2, Value.Json>,
        List.append(&2, Value.Json, x <> xs, Nil{}), x <> xs,
        append_nil(x <> xs))
    case Con{_, _} Check.Wrong{_}:
      {==}

# what a record's errors have
def Has(all: List<&2, Value.Json>, +some: List<&2, Value.Json>) -> Type:
  Sigma<&2, &2, List<&2, Value.Json>, before =>
    Sigma<&2, &2, List<&2, Value.Json>, after =>
      {all == List.append(&2, Value.Json, before,
        List.append(&2, Value.Json, some, after)) : List<&2, Value.Json>}>>

# what a record tells of a name, once it is named whether it is the first
# field's: that field's errors, or those of the fields after it, have it
law row_has:
  for +same: Bool
  for +next: String
  for +name: String
  for +names: List<&2, String>
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  for +own: List<&2, Value.Json>
  for +rest: List<&2, Value.Json>
  for +as_same: {String.eq(name, next) == same : Bool}
  for +declared: {Declared.has(name, next <> names) == True{} : Bool}
  for ih: @d: {Declared.has(name, names) == True{} : Bool} ->
    Has(rest, Check.repeated(Value.JStr{name} <> way, value, name))
  Has(List.append(&2, Value.Json,
      List.append(&2, Value.Json,
        Check.repeated(Value.JStr{next} <> way, value, next), own), rest),
    Check.repeated(Value.JStr{name} <> way, value, name))

# the fields after it have it, so the row's errors do
law later_has:
  for +before_it: List<&2, Value.Json>
  for +rest: List<&2, Value.Json>
  for +some: List<&2, Value.Json>
  for ih: Has(rest, some)
  Has(List.append(&2, Value.Json, before_it, rest), some)

# by append_assoc
def later_has(before_it, rest, some, ih):
  match ih:
    case Tuple{+before, more}:
      match more:
        case Tuple{+after, +told}:
          (List.append(&2, Value.Json, before_it, before), (after,
            Equal.trans(List<&2, Value.Json>,
              List.append(&2, Value.Json, before_it, rest),
              List.append(&2, Value.Json, before_it,
                List.append(&2, Value.Json, before,
                  List.append(&2, Value.Json, some, after))),
              List.append(&2, Value.Json,
                List.append(&2, Value.Json, before_it, before),
                List.append(&2, Value.Json, some, after)),
              Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>,
                x => List.append(&2, Value.Json, before_it, x), rest,
                List.append(&2, Value.Json, before,
                  List.append(&2, Value.Json, some, after)), told),
              append_assoc(before_it, before,
                List.append(&2, Value.Json, some, after)))))

# by the cases of same, with later_has
def row_has(
  same,
  next,
  name,
  names,
  way,
  value,
  own,
  rest,
  as_same,
  declared,
  ih
):
  match same:
    case True{}:
      +some = {Check.repeated(Value.JStr{name} <> way, value, name)
        : List<&2, Value.Json>}
      %Text.text_equal(name, next, as_same) :
        Has(List.append(&2, Value.Json,
          List.append(&2, Value.Json,
            Check.repeated(Value.JStr{_} <> way, value, _), own), rest), some)
      (Nil{}, (List.append(&2, Value.Json, own, rest),
        Equal.sym(List<&2, Value.Json>,
          List.append(&2, Value.Json, some,
            List.append(&2, Value.Json, own, rest)),
          List.append(&2, Value.Json,
            List.append(&2, Value.Json, some, own), rest),
          append_assoc(some, own, rest))))
    case False{}:
      later_has(List.append(&2, Value.Json,
          Check.repeated(Value.JStr{next} <> way, value, next), own), rest,
        Check.repeated(Value.JStr{name} <> way, value, name),
        ih(later(False{}, name, next, names, as_same, declared, {==})))

# a row's errors are what is told of its first field's name, that field's
# others, and those of the fields after it
law row_errors:
  for -A: Data
  for -B: Data
  for +twice: List<&2, Value.Json>
  for +own: Check.Read<A>
  for +after: Check.Read<List<&2, B>>
  {Check.errors.of(List<&2, Sigma<&2, &2, A, _ => B>>,
      Check.cons(Sigma<&2, &2, A, _ => B>,
        Check.both(A, B, Check.after(A, twice, own), Check.first(B, after)),
        Check.Good{Nil{}}))
    == List.append(&2, Value.Json,
      List.append(&2, Value.Json, twice, Check.errors.of(A, own)),
      Check.errors.of(List<&2, B>, after)) : List<&2, Value.Json>}

# by one_errors, both_errors, after_errors and first_errors
def row_errors(A, B, twice, own, after):
  +one = {Check.after(A, twice, own) : Check.Read<A>}
  +two = {Check.first(B, after) : Check.Read<B>}
  Equal.trans(List<&2, Value.Json>,
    Check.errors.of(List<&2, Sigma<&2, &2, A, _ => B>>,
      Check.cons(Sigma<&2, &2, A, _ => B>, Check.both(A, B, one, two),
        Check.Good{Nil{}})),
    Check.errors.of(Sigma<&2, &2, A, _ => B>, Check.both(A, B, one, two)),
    List.append(&2, Value.Json,
      List.append(&2, Value.Json, twice, Check.errors.of(A, own)),
      Check.errors.of(List<&2, B>, after)),
    one_errors(Sigma<&2, &2, A, _ => B>, Check.both(A, B, one, two)),
    Equal.trans(List<&2, Value.Json>,
      Check.errors.of(Sigma<&2, &2, A, _ => B>, Check.both(A, B, one, two)),
      List.append(&2, Value.Json, Check.errors.of(A, one),
        Check.errors.of(B, two)),
      List.append(&2, Value.Json,
        List.append(&2, Value.Json, twice, Check.errors.of(A, own)),
        Check.errors.of(List<&2, B>, after)),
      both_errors(A, B, one, two),
      Equal.trans(List<&2, Value.Json>,
        List.append(&2, Value.Json, Check.errors.of(A, one),
          Check.errors.of(B, two)),
        List.append(&2, Value.Json,
          List.append(&2, Value.Json, twice, Check.errors.of(A, own)),
          Check.errors.of(B, two)),
        List.append(&2, Value.Json,
          List.append(&2, Value.Json, twice, Check.errors.of(A, own)),
          Check.errors.of(List<&2, B>, after)),
        Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>,
          x => List.append(&2, Value.Json, x, Check.errors.of(B, two)),
          Check.errors.of(A, one),
          List.append(&2, Value.Json, twice, Check.errors.of(A, own)),
          after_errors(A, twice, own)),
        Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>,
          x => List.append(&2, Value.Json,
            List.append(&2, Value.Json, twice, Check.errors.of(A, own)), x),
          Check.errors.of(B, two), Check.errors.of(List<&2, B>, after),
          first_errors(B, after)))))

def Laws.record_tells(shape, way, value, name, declared):
  match shape:
    case S.Row{+next, _, +presence, +of, +rest}:
      +at = {Check.At{way, value} : Check.At}
      +to = {Value.JStr{next} <> way : List<&2, Value.Json>}
      +got = {Check.member(value, next) : Maybe<&2, Value.Json>}
      +twice = {Check.repeated(to, value, next) : List<&2, Value.Json>}
      +own = {Check.own(S.Of(of), presence, to, got, at,
        Check.read(of, Check.given(S.sent(presence, of), to, got)))
        : Check.Read<S.Held(presence, S.Of(of))>}
      +after = {Check.read(rest, [at]) : Check.Read<List<&2, S.Of(rest)>>}
      %Equal.sym(List<&2, Value.Json>,
          Check.errors.of(List<&2, S.Of(shape)>, Check.read(shape, [at])),
          List.append(&2, Value.Json,
            List.append(&2, Value.Json, twice,
              Check.errors.of(S.Held(presence, S.Of(of)), own)),
            Check.errors.of(List<&2, S.Of(rest)>, after)),
          row_errors(S.Held(presence, S.Of(of)), S.Of(rest), twice, own,
            after)) :
        Has(_, Check.repeated(Value.JStr{name} <> way, value, name))
      row_has(String.eq(name, next), next, name, Declared.names(rest), way,
        value, Check.errors.of(S.Held(presence, S.Of(of)), own),
        Check.errors.of(List<&2, S.Of(rest)>, after), {==}, declared,
        d => Laws.record_tells(rest, way, value, name, d))
    case S.Str{}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.One{_}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Formed{_}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Whole{_, _}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Signed{_, _}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Dec{}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Flag{}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Many{_}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Opt{_}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Named{_, _}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Strict{_}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Dict{_}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Obj{}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.Any{}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))
    case S.End{}:
      Empty.absurd(Has(Check.errors.of(List<&2, S.Of(shape)>,
          Check.read(shape, [Check.At{way, value}])),
        Check.repeated(Value.JStr{name} <> way, value, name)),
        Bools.impossible(declared))

def Laws.second_skips(key, value, more, name, differ):
  %Equal.sym(Bool, Value.find.eq(key, name), False{}, Equal.trans(Bool,
      Value.find.eq(key, name), String.eq(key, name), False{},
      Text.find_as_text(key, name), differ)) :
    {Check.second.on(_, more, name, _u => Check.second(more, name))
      == Check.second(more, name) : Maybe<&2, Value.Json>}
  {==}

def Laws.second_takes(value, more, name):
  %Equal.sym(Bool, Value.find.eq(name, name), True{}, Equal.trans(Bool,
      Value.find.eq(name, name), String.eq(name, name), True{},
      Text.find_as_text(name, name), Text.text_same(name))) :
    {Check.second.on(_, more, name, _u => Check.second(more, name))
      == Check.member.in(more, name) : Maybe<&2, Value.Json>}
  {==}

def Laws.once_passes(name, says, presence, of, rest, way, value, once):
  +at = {Check.At{way, value} : Check.At}
  +to = {Value.JStr{name} <> way : List<&2, Value.Json>}
  +got = {Check.member(value, name) : Maybe<&2, Value.Json>}
  +twice = {Check.repeated(to, value, name) : List<&2, Value.Json>}
  +own = {Check.own(S.Of(of), presence, to, got, at,
    Check.read(of, Check.given(S.sent(presence, of), to, got)))
    : Check.Read<S.Held(presence, S.Of(of))>}
  +after = {Check.read(rest, [at]) : Check.Read<List<&2, S.Of(rest)>>}
  Equal.trans(List<&2, Value.Json>,
    Check.errors.of(List<&2, S.Of(S.Row{name, says, presence, of, rest})>,
      Check.read(S.Row{name, says, presence, of, rest}, [at])),
    List.append(&2, Value.Json,
      List.append(&2, Value.Json, twice,
        Check.errors.of(S.Held(presence, S.Of(of)), own)),
      Check.errors.of(List<&2, S.Of(rest)>, after)),
    List.append(&2, Value.Json,
      Check.errors.of(S.Held(presence, S.Of(of)), own),
      Check.errors.of(List<&2, S.Of(rest)>, after)),
    row_errors(S.Held(presence, S.Of(of)), S.Of(rest), twice, own, after),
    Equal.cong(List<&2, Value.Json>, List<&2, Value.Json>,
      x => List.append(&2, Value.Json,
        List.append(&2, Value.Json, x,
          Check.errors.of(S.Held(presence, S.Of(of)), own)),
        Check.errors.of(List<&2, S.Of(rest)>, after)),
      twice, Nil{}, once))
