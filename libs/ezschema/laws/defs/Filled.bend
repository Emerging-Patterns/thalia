# Filling a record by the names of its fields.
import Base
import ../../src/shape.bend as S

# that a name was the field's, and `go` is so of what comes after it
def Taken(
  same: Bool,
  -name: String,
  -given: String,
  -A: Type,
  got: S.Next(same, name, given, A),
  go: A -> Type
) -> Type:
  match same:
    case True{}:
      go(got)
    case False{}:
      Empty

# that `made`, a function of the names and values of a record, takes each
# field's own name, and gives `out` when each has its part of this value
def Fills(
  shape: S.Shape,
  -R: Type,
  made: S.Makes(shape, R),
  value: S.Of(shape),
  out: R
) -> Type:
  match shape:
    case S.Named{_, of}:
      Fills(of, R, made, value, out)
    case S.Strict{of}:
      Fills(of, R, made, value, out)
    case S.End{}:
      {made == out : R}
    case S.Row{+name, _, presence, of, rest}:
      (one, others) = value
      Taken(String.eq(name, name), name, name,
        S.Held(presence, S.Of(of)) -> S.Makes(rest, R), made(name),
        next => Fills(rest, R, next(one), others, out))
    case S.Str{}:
      {made(value) == out : R}
    case S.One{_}:
      {made(value) == out : R}
    case S.Formed{_}:
      {made(value) == out : R}
    case S.Whole{_, _}:
      {made(value) == out : R}
    case S.Signed{_, _}:
      {made(value) == out : R}
    case S.Dec{}:
      {made(value) == out : R}
    case S.Flag{}:
      {made(value) == out : R}
    case S.Many{_}:
      {made(value) == out : R}
    case S.Opt{_}:
      {made(value) == out : R}
    case S.Obj{}:
      {made(value) == out : R}
    case S.Dict{_}:
      {made(value) == out : R}
    case S.Any{}:
      {made(value) == out : R}
