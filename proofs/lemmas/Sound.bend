# What was read of two things is sound when both are.
import Base
import ezjson@1.8.0.0/src/value.bend as Value
import ../../laws/defs/Reads.bend as Defs
import ../../src/check.bend as Check
import ./Bools.bend as Bools

# more told is something told
law told_more:
  for +one: List<&2, Value.Json>
  for +two: List<&2, Value.Json>
  for +hh: {Defs.told(one) == True{} : Bool}
  {Defs.told(List.append(&2, Value.Json, one, two)) == True{} : Bool}

def told_more(one, two, hh):
  match one:
    case Nil{}:
      Empty.absurd({Defs.told(two) == True{} : Bool}, Bools.impossible(hh))
    case Con{_, _}:
      {==}

# so it is after anything
law told_after:
  for +one: List<&2, Value.Json>
  for +two: List<&2, Value.Json>
  for +hh: {Defs.told(two) == True{} : Bool}
  {Defs.told(List.append(&2, Value.Json, one, two)) == True{} : Bool}

def told_after(one, two, hh):
  match one:
    case Nil{}:
      hh
    case Con{_, _}:
      {==}

# the next step of what was read
law then_sound:
  for -A: Data
  for -B: Data
  for -pa: A -> Bool
  for -pb: B -> Bool
  for +got: Check.Read<A>
  for go: A -> Check.Read<B>
  for +hh: {Defs.sound(A, pa, got) == True{} : Bool}
  for step: @+value: A -> @+ok: {pa(value) == True{} : Bool}
    -> {Defs.sound(B, pb, go(value)) == True{} : Bool}
  {Defs.sound(B, pb, Check.then(A, B, got, go)) == True{} : Bool}

def then_sound(A, B, pa, pb, got, go, hh, step):
  match got:
    case Check.Good{+value}:
      step(value, hh)
    case Check.Wrong{errors}:
      hh

# two values
law both_sound:
  for -A: Data
  for -B: Data
  for -pa: A -> Bool
  for -pb: B -> Bool
  for -pc: Sigma<&2, &2, A, _ => B> -> Bool
  for +one: Check.Read<A>
  for +two: Check.Read<B>
  for +h1: {Defs.sound(A, pa, one) == True{} : Bool}
  for +h2: {Defs.sound(B, pb, two) == True{} : Bool}
  for step: @+xx: A -> @+yy: B -> @+e1: {pa(xx) == True{} : Bool}
    -> @+e2: {pb(yy) == True{} : Bool} -> {pc((xx, yy)) == True{} : Bool}
  {Defs.sound(Sigma<&2, &2, A, _ => B>, pc, Check.both(A, B, one, two))
    == True{} : Bool}

def both_sound(A, B, pa, pb, pc, one, two, h1, h2, step):
  match one two:
    case Check.Good{+xx} Check.Good{+yy}:
      step(xx, yy, h1, h2)
    case Check.Wrong{_} Check.Good{_}:
      h1
    case Check.Good{_} Check.Wrong{_}:
      h2
    case Check.Wrong{+xs} Check.Wrong{+ys}:
      told_more(xs, ys, h1)

# a value and those after it
law cons_sound:
  for -A: Data
  for -pa: A -> Bool
  for -pb: List<&2, A> -> Bool
  for -pc: List<&2, A> -> Bool
  for +one: Check.Read<A>
  for +more: Check.Read<List<&2, A>>
  for +h1: {Defs.sound(A, pa, one) == True{} : Bool}
  for +h2: {Defs.sound(List<&2, A>, pb, more) == True{} : Bool}
  for step: @+xx: A -> @+xs: List<&2, A> -> @+e1: {pa(xx) == True{} : Bool}
    -> @+e2: {pb(xs) == True{} : Bool} -> {pc(xx <> xs) == True{} : Bool}
  {Defs.sound(List<&2, A>, pc, Check.cons(A, one, more)) == True{} : Bool}

def cons_sound(A, pa, pb, pc, one, more, h1, h2, step):
  match one more:
    case Check.Good{+xx} Check.Good{+xs}:
      step(xx, xs, h1, h2)
    case Check.Wrong{_} Check.Good{_}:
      h1
    case Check.Good{_} Check.Wrong{_}:
      h2
    case Check.Wrong{+xs} Check.Wrong{+ys}:
      told_more(xs, ys, h1)

# a value with something wrong on the way to it, or not
law after_sound:
  for -A: Data
  for -pa: A -> Bool
  for +errors: List<&2, Value.Json>
  for +got: Check.Read<A>
  for +hh: {Defs.sound(A, pa, got) == True{} : Bool}
  {Defs.sound(A, pa, Check.after(A, errors, got)) == True{} : Bool}

def after_sound(A, pa, errors, got, hh):
  match errors got:
    case Nil{} Check.Good{_}:
      hh
    case Nil{} Check.Wrong{_}:
      hh
    case Con{_, _} Check.Good{_}:
      {==}
    case Con{_, _} Check.Wrong{_}:
      {==}

# whatever was read, something is told when it was on the way
law after_told:
  for -A: Data
  for -pa: A -> Bool
  for +errors: List<&2, Value.Json>
  for +got: Check.Read<A>
  for +hh: {Defs.told(errors) == True{} : Bool}
  {Defs.sound(A, pa, Check.after(A, errors, got)) == True{} : Bool}

def after_told(A, pa, errors, got, hh):
  match errors got:
    case Nil{} got:
      Empty.absurd({Defs.sound(A, pa, Check.after(A, Nil{}, got)) == True{}
        : Bool}, Bools.impossible(hh))
    case Con{_, _} Check.Good{_}:
      {==}
    case Con{_, _} Check.Wrong{_}:
      {==}

# a value with something wrong after it, or not
law before_sound:
  for -A: Data
  for -pa: A -> Bool
  for +got: Check.Read<A>
  for +errors: List<&2, Value.Json>
  for +hh: {Defs.sound(A, pa, got) == True{} : Bool}
  {Defs.sound(A, pa, Check.before(A, got, errors)) == True{} : Bool}

def before_sound(A, pa, got, errors, hh):
  match got errors:
    case Check.Good{_} Nil{}:
      hh
    case Check.Wrong{_} Nil{}:
      hh
    case Check.Good{_} Con{_, _}:
      {==}
    case Check.Wrong{+had} Con{+error, +more}:
      told_more(had, error <> more, hh)

# a value there is one of, of as much JSON
law first_sound:
  for -A: Data
  for -pa: A -> Bool
  for -ps: List<&2, A> -> Bool
  for +at: Check.At
  for +got: Check.Read<List<&2, A>>
  for +hh: {Defs.sound(List<&2, A>,
    values => Bool.and(Defs.as_many(A, [at], values), ps(values)), got)
    == True{} : Bool}
  for step: @+xx: A -> @+ee: {ps([xx]) == True{} : Bool}
    -> {pa(xx) == True{} : Bool}
  {Defs.sound(A, pa, Check.first(A, got)) == True{} : Bool}

def first_sound(A, pa, ps, at, got, hh, step):
  match got:
    case Check.Wrong{_}:
      hh
    case Check.Good{Nil{}}:
      Empty.absurd({False{} == True{} : Bool},
        Bools.impossible(hh))
    case Check.Good{Con{+xx, Nil{}}}:
      step(xx, hh)
    case Check.Good{Con{+xx, Con{+yy, +ys}}}:
      Empty.absurd({pa(xx) == True{} : Bool},
        Bools.impossible(hh))

# a value there may be one of, of at most as much
law perhaps_sound:
  for -A: Data
  for -pa: Maybe<&2, A> -> Bool
  for -ps: List<&2, A> -> Bool
  for +null: Bool
  for +at: Check.At
  for +got: Check.Read<List<&2, A>>
  for +hh: {Defs.sound(List<&2, A>, values => Bool.and(
    Defs.as_many(A, Bool.pick(List<&2, Check.At>, null, Nil{}, [at]), values),
    ps(values)), got) == True{} : Bool}
  for +none: {pa(None{}) == True{} : Bool}
  for step: @+xx: A -> @+ee: {ps([xx]) == True{} : Bool}
    -> {pa(Some{xx}) == True{} : Bool}
  {Defs.sound(Maybe<&2, A>, pa, Check.perhaps(A, got)) == True{} : Bool}

def perhaps_sound(A, pa, ps, null, at, got, hh, none, step):
  match null got:
    case _ Check.Wrong{_}:
      hh
    case _ Check.Good{Nil{}}:
      none
    case True{} Check.Good{Con{+xx, +xs}}:
      Empty.absurd({pa(Some{xx}) == True{} : Bool},
        Bools.impossible(hh))
    case False{} Check.Good{Con{+xx, Nil{}}}:
      step(xx, hh)
    case False{} Check.Good{Con{+xx, Con{+yy, +ys}}}:
      Empty.absurd({pa(Some{xx}) == True{} : Bool},
        Bools.impossible(hh))
