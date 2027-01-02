# A field of a record by its name: `make` the other way.
import Base
import 0x0dcd635e47a96b010e60ca265118e226/src/shape.bend as S

# nothing is of this type: the compiler shows it for a name that is not there
type NoFieldNamed<-name: String> is Data:  # noqa: L001 only the compiler shows it
  NoFieldNamed{}

# the first of two types or the second
def Pick(one: Bool, A: Data, B: Data) -> Data:  # noqa: L001 its type says which field it is
  match one:
    case True{}:
      A
    case False{}:
      B

# the type of the field of a name
def At(shape: S.Shape, +name: String) -> Data:  # noqa: L001 its type says which field it is
  match shape:
    case S.Named{_, of}:
      At(of, name)
    case S.Strict{of}:
      At(of, name)
    case S.Row{other, _, presence, of, rest}:
      Pick(String.eq(other, name), S.Held(presence, S.Of(of)), At(rest, name))
    case _:
      NoFieldNamed<name>

# the first of two values or the second
def pick(one: Bool, -A: Data, -B: Data, a: A, b: B) -> Pick(one, A, B):  # noqa: L001 its type says which field it is
  match one:
    case True{}:
      a
    case False{}:
      b

# the value of the field of a name
def at(  # noqa: L001 its type says which field it is
  shape: S.Shape,
  +name: String,
  value: S.Of(shape)
) -> At(shape, name):
  match shape value:
    case S.Named{_, of} value:
      at(of, name, value)
    case S.Strict{of} value:
      at(of, name, value)
    case S.Row{other, _, presence, of, rest} row:
      (value, more) = row
      pick(String.eq(other, name), S.Held(presence, S.Of(of)), At(rest, name),
        value, at(rest, name, more))
    case S.Str{} _:
      NoFieldNamed{}
    case S.One{_} _:
      NoFieldNamed{}
    case S.Formed{_} _:
      NoFieldNamed{}
    case S.Whole{_, _} _:
      NoFieldNamed{}
    case S.Signed{_, _} _:
      NoFieldNamed{}
    case S.Dec{} _:
      NoFieldNamed{}
    case S.Flag{} _:
      NoFieldNamed{}
    case S.Many{_} _:
      NoFieldNamed{}
    case S.Opt{_} _:
      NoFieldNamed{}
    case S.Obj{} _:
      NoFieldNamed{}
    case S.Dict{_} _:
      NoFieldNamed{}
    case S.Any{} _:
      NoFieldNamed{}
    case S.End{} _:
      NoFieldNamed{}
