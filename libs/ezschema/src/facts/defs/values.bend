# When values fit their shape.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ../../number.bend as N
import ../../form.bend as Form
import ../../shape.bend as S
import ../../declared.bend as Declared
import ../../check.bend as Check

# whether a number is not above what it may be
def under(value: U32, most: Maybe<&2, U32>) -> Bool:
  match most:
    case None{}:
      True{}
    case Some{most}:
      Bool.not(U32.is_gt(value, most))  # noqa: S012 as check.bend asks it

# whether a whole number is not below what it may be
def int.over(value: N.Int, least: Maybe<&2, N.Int>) -> Bool:
  match least:
    case None{}:
      True{}
    case Some{least}:
      Bool.not(N.less(value, least))

# whether a whole number is not above what it may be
def int.under(value: N.Int, most: Maybe<&2, N.Int>) -> Bool:
  match most:
    case None{}:
      True{}
    case Some{most}:
      Bool.not(N.less(most, value))

# whether every value of a list fits a shape: a text is one of its names, a
# number is within its bounds and is a JSON number, an object is one, and what
# is in them fits too
def fit(+shape: S.Shape, values: List<&2, S.Of(shape)>) -> Bool:
  match shape values:
    case _ Nil{}:
      True{}
    case S.Str{} Con{_, more}:
      fit(S.Str{}, more)
    case S.One{+names} Con{value, more}:
      Bool.and(List.contains(~String, ~String.eq, names, value),
        fit(S.One{names}, more))
    case S.Formed{+form} Con{value, more}:
      Bool.and(Form.holds(form, value), fit(S.Formed{form}, more))
    case S.Whole{+low, +high} Con{+value, more}:
      Bool.and(Bool.and(Bool.not(U32.is_lt(value, low)), under(value, high)),  # noqa: S012 as check.bend asks it
        fit(S.Whole{low, high}, more))
    case S.Signed{+low, +high} Con{+value, more}:
      Bool.and(Bool.and(int.over(value, low), int.under(value, high)),
        fit(S.Signed{low, high}, more))
    case S.Dec{} Con{S.Decimal{digits}, more}:
      Bool.and(Value.num.ok(digits), fit(S.Dec{}, more))
    case S.Flag{} Con{_, more}:
      fit(S.Flag{}, more)
    case S.Obj{} Con{value, more}:
      Bool.and(Json.is_obj(value), fit(S.Obj{}, more))
    case S.Any{} Con{_, more}:
      fit(S.Any{}, more)
    case S.Many{+of} Con{value, more}:
      Bool.and(fit(of, value), fit(S.Many{of}, more))
    case S.Opt{+of} Con{value, more}:
      Bool.and(fit(of, S.some(S.Of(of), value)), fit(S.Opt{of}, more))
    case S.Named{+name, +of} Con{value, more}:
      Bool.and(fit(of, [value]), fit(S.Named{name, of}, more))
    case S.Strict{+of} Con{value, more}:
      Bool.and(fit(of, [value]), fit(S.Strict{of}, more))
    case S.Dict{+of} Con{+value, more}:
      Bool.and(Bool.and(Declared.distinct(S.keys(S.Of(of), value)), fit(of, S.items(S.Of(of), value))),
        fit(S.Dict{of}, more))
    case S.End{} Con{_, more}:
      fit(S.End{}, more)
    case S.Row{+name, +says, +presence, +of, +rest} Con{(value, others), more}:
      Bool.and(Bool.and(fit(of, S.held(presence, S.Of(of), value)),
        fit(rest, [others])), fit(S.Row{name, says, presence, of, rest}, more))

# whether a value there may be, or none, is not written as null, which would
# be read as none: a null in an `any`, or a None in a nullable of a nullable
def told(values: List<&2, Value.Json>) -> Bool:
  match values:
    case Nil{}:
      True{}
    case Con{value, _}:
      Bool.not(Check.is_null(value))

# those of a field that may be missing
def told.in(presence: S.Presence, +of: S.Shape, values: List<&2, Value.Json>) -> Bool:
  match presence:
    case S.Optional{}:
      Bool.or(S.nullable(of), told(values))
    case _:
      True{}

# whether a whole number is not a 0 below 0, which `minus` never makes
def one_zero(value: N.Int) -> Bool:
  match value:
    case N.Plus{_}:
      True{}
    case N.Minus{size}:
      Bool.not(U32.is_zero(size))

# whether every value of a list has a JSON of its own
def plain(+shape: S.Shape, values: List<&2, S.Of(shape)>) -> Bool:
  match shape values:
    case _ Nil{}:
      True{}
    case S.Signed{+low, +high} Con{value, more}:
      Bool.and(one_zero(value), plain(S.Signed{low, high}, more))
    case S.Many{+of} Con{value, more}:
      Bool.and(plain(of, value), plain(S.Many{of}, more))
    case S.Opt{+of} Con{+value, more}:
      Bool.and(Bool.and(told(S.write(of, S.some(S.Of(of), value))),
        plain(of, S.some(S.Of(of), value))), plain(S.Opt{of}, more))
    case S.Named{+name, +of} Con{value, more}:
      Bool.and(plain(of, [value]), plain(S.Named{name, of}, more))
    case S.Strict{+of} Con{value, more}:
      Bool.and(plain(of, [value]), plain(S.Strict{of}, more))
    case S.Dict{+of} Con{value, more}:
      Bool.and(plain(of, S.items(S.Of(of), value)), plain(S.Dict{of}, more))
    case S.Row{+name, +says, +presence, +of, +rest} Con{(+value, others), more}:
      Bool.and(Bool.and(Bool.and(
        told.in(presence, of, S.write(of, S.held(presence, S.Of(of), value))),
        plain(of, S.held(presence, S.Of(of), value))), plain(rest, [others])),
        plain(S.Row{name, says, presence, of, rest}, more))
    case +shape Con{_, more}:
      plain(shape, more)

# each value of a list as JSON
def each_json(+of: S.Shape, values: List<&2, S.Of(of)>) -> List<&2, Value.Json>:
  match values:
    case Nil{}:
      Nil{}
    case Con{value, more}:
      S.json(of, value) <> each_json(of, more)
