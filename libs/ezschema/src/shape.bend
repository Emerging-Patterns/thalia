# What a value may be, declared once. The type of the value (`Of`), the function
# that puts one together (`make`), its JSON (`json`), what is checked of it
# (check.bend) and its JSON schema (json_schema.bend) come from it.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import ./form.bend as Form
import ./number.bend as N

# a number by its decimal digits: no binary float comes near it
type Decimal is Data:
  Decimal{digits: String}

# whether a field has to be there: it has to; it may be missing or null, and is
# a Maybe; this value stands in for a missing one; or it may be left out, and is
# a Maybe, but a null in it is read as its shape reads one
type Presence is Data:
  Needed{}
  Optional{}
  Or{value: Value.Json}
  Omittable{}

# A record is a chain of rows, because Bend has no function that recurses over
# a list inside a tree; `record` makes one from a list.
type Shape is Data:
  Str{}
  One{names: List<&2, String>}
  Formed{form: Form.Form}
  Whole{low: U32, high: Maybe<&2, U32>}
  Signed{low: Maybe<&2, N.Int>, high: Maybe<&2, N.Int>}
  Dec{}
  Flag{}
  Many{of: Shape}
  Opt{of: Shape}
  Named{name: String, of: Shape}
  Obj{}
  Any{}
  End{}
  Row{name: String, says: String, presence: Presence, shape: Shape,
    rest: Shape}
  Strict{of: Shape}
  Dict{of: Shape}

# a field of a record: its name and what it says of itself
type Field is Data:
  Field{name: String, says: String, presence: Presence, shape: Shape}

# an object with these fields
def record(fields: List<&2, Field>) -> Shape:
  match fields:
    case Nil{}:
      End{}
    case Con{Field{name, says, presence, shape}, more}:
      Row{name, says, presence, shape, record(more)}

# a name with a value
def Named.value(A: Data) -> Data:
  Sigma<&2, &2, String, _ => A>

# --- the type of a value ---

# the type of a field's value
def Held(presence: Presence, A: Data) -> Data:
  match presence:
    case Optional{}:
      Maybe<&2, A>
    case Needed{}:
      A
    case Or{_}:
      A
    case Omittable{}:
      Maybe<&2, A>

# the type of a shape's values
def Of(shape: Shape) -> Data:
  match shape:
    case Str{}:
      String
    case One{_}:
      String
    case Formed{_}:
      String
    case Whole{_, _}:
      U32
    case Signed{_, _}:
      N.Int
    case Dec{}:
      Decimal
    case Flag{}:
      Bool
    case Many{of}:
      List<&2, Of(of)>
    case Opt{of}:
      Maybe<&2, Of(of)>
    case Named{_, of}:
      Of(of)
    case Strict{of}:
      Of(of)
    case Dict{of}:
      List<&2, Named.value(Of(of))>
    case Obj{}:
      Value.Json
    case Any{}:
      Value.Json
    case End{}:
      Unit
    case Row{_, _, presence, shape, rest}:
      Sigma<&2, &2, Held(presence, Of(shape)), _ => Of(rest)>

# --- putting a record together ---

# what is left of `make` when the name it was given is not the next field's: it
# takes nothing, and the compiler shows both names
type TheNextFieldIs<-name: String, -given: String> is Data:
  TheNextFieldIs{}

# `A` when the names are the same
def Next(same: Bool, -name: String, -given: String, A: Type) -> Type:
  match same:
    case True{}:
      A
    case False{}:
      TheNextFieldIs<name, given>

# a value of `Next`
def next(
  same: Bool,
  -name: String,
  -given: String,
  -A: Type,
  value: A
) -> Next(same, name, given, A):
  match same:
    case True{}:
      value
    case False{}:
      TheNextFieldIs{}

# a function of a record's fields, each a name and a value, one after the
# other; of any other value, a function of that value
def Makes(shape: Shape, R: Type) -> Type:
  match shape:
    case Named{_, of}:
      Makes(of, R)
    case Strict{of}:
      Makes(of, R)
    case End{}:
      R
    case Row{+name, _, presence, shape, rest}:
      @+given: String -> Next(String.eq(given, name), name, given,
        Held(presence, Of(shape)) -> Makes(rest, R))
    case +other:
      Of(other) -> R

# `make`, with what is done with the value
def make.on(shape: Shape, -R: Type, done: Of(shape) -> R) -> Makes(shape, R):
  match shape:
    case Named{_, of}:
      make.on(of, R, done)
    case Strict{of}:
      make.on(of, R, done)
    case End{}:
      done(Unit{})
    case Row{+name, _, presence, shape, rest}:
      given => next(String.eq(given, name), name, given,
        Held(presence, Of(shape)) -> Makes(rest, R),
        value => make.on(rest, R, more => done((value, more))))
    case Str{}:
      done
    case One{_}:
      done
    case Formed{_}:
      done
    case Whole{_, _}:
      done
    case Signed{_, _}:
      done
    case Dec{}:
      done
    case Flag{}:
      done
    case Many{_}:
      done
    case Opt{_}:
      done
    case Obj{}:
      done
    case Any{}:
      done
    case Dict{_}:
      done

# the value of a record with these fields, each after its name, in the order
# they are declared. A wrong name, one too many or too few, or a value of
# another type doesn't compile
def make(+shape: Shape) -> Makes(shape, Of(shape)):
  make.on(shape, Of(shape), value => value)

# --- a value as JSON ---

# the one value of a list
def head(values: List<&2, Value.Json>) -> Value.Json:
  match values:
    case Nil{}:
      Json.null()
    case Con{value, _}:
      value

# an object with one more member, before the others; none when there is no value
def put(
  name: String,
  values: List<&2, Value.Json>,
  obj: Value.Json
) -> Value.Json:
  match values obj:
    case Con{value, _} Value.JObj{members}:
      Value.JObj{Value.JPair{name, value, members}}
    case _ obj:
      obj

# what there is of a value there may be
def some(-A: Data, value: Maybe<&2, A>) -> List<&2, A>:
  match value:
    case None{}:
      Nil{}
    case Some{value}:
      [value]

# the none of a shape that may be null, when it is one
def unsent(shape: Shape) -> Maybe<&2, Of(shape)>:
  match shape:
    case Opt{_}:
      Some{None{}}
    case Named{_, of}:
      unsent(of)
    case _:
      None{}

# whether a null is a value of a shape
def nullable(shape: Shape) -> Bool:
  match shape:
    case Opt{_}:
      True{}
    case Named{_, of}:
      nullable(of)
    case _:
      False{}

# the presence a field's member is read and told of by: a null in an optional
# field is its value when the shape may be null, and none at all when it may
# not
def sent(presence: Presence, +of: Shape) -> Presence:
  match presence:
    case Optional{}:
      Bool.pick(Presence, nullable(of), Needed{}, Optional{})
    case Needed{}:
      Needed{}
    case Or{value}:
      Or{value}
    case Omittable{}:
      Omittable{}

# what there is of a field's value
def held(
  presence: Presence,
  -A: Data,
  value: Held(presence, A)
) -> List<&2, A>:
  match presence:
    case Optional{}:
      some(A, value)
    case Needed{}:
      [value]
    case Or{_}:
      [value]
    case Omittable{}:
      some(A, value)

# --- the members of a map ---

# the names of a map's value, in order
def keys(-A: Data, members: List<&2, Named.value(A)>) -> List<&2, String>:
  match members:
    case Nil{}:
      Nil{}
    case Con{Tuple{name, _}, more}:
      name <> keys(A, more)

# its values, in the same order
def items(-A: Data, members: List<&2, Named.value(A)>) -> List<&2, A>:
  match members:
    case Nil{}:
      Nil{}
    case Con{Tuple{_, value}, more}:
      value <> items(A, more)

# each value after its name
def zip(-A: Data, names: List<&2, String>, values: List<&2, A>) -> List<&2, Named.value(A)>:
  match names values:
    case Con{name, more} Con{value, others}:
      (name, value) <> zip(A, more, others)
    case _ _:
      Nil{}

# the members of an object with these names and values
def paired(names: List<&2, String>, values: List<&2, Value.Json>) -> Value.Json:
  match names values:
    case Con{name, more} Con{value, others}:
      Value.JPair{name, value, paired(more, others)}
    case _ _:
      Value.JNil{}

# Every value of a list, all of one shape. It takes a list because a function
# may only call itself on a part of what it got: a list, a value that may be
# null and a field that may be missing are lists too.
def write(
  +shape: Shape,
  values: List<&2, Of(shape)>
) -> List<&2, Value.Json>:
  match shape values:
    case _ Nil{}:
      Nil{}
    case Str{} Con{value, more}:
      Json.str(value) <> write(Str{}, more)
    case One{+names} Con{value, more}:
      Json.str(value) <> write(One{names}, more)
    case Formed{+form} Con{value, more}:
      Json.str(value) <> write(Formed{form}, more)
    case Whole{+low, +high} Con{value, more}:
      Json.num(N.digits(value)) <> write(Whole{low, high}, more)
    case Signed{+low, +high} Con{value, more}:
      Json.num(N.show(value)) <> write(Signed{low, high}, more)
    case Dec{} Con{Decimal{digits}, more}:
      Json.num(digits) <> write(Dec{}, more)
    case Flag{} Con{value, more}:
      Json.bool(value) <> write(Flag{}, more)
    case Obj{} Con{value, more}:
      value <> write(Obj{}, more)
    case Any{} Con{value, more}:
      value <> write(Any{}, more)
    case Many{+of} Con{value, more}:
      Json.arr(write(of, value)) <> write(Many{of}, more)
    case Opt{+of} Con{value, more}:
      head(write(of, some(Of(of), value))) <> write(Opt{of}, more)
    case Named{+name, +of} Con{value, more}:
      head(write(of, [value])) <> write(Named{name, of}, more)
    case Strict{+of} Con{value, more}:
      head(write(of, [value])) <> write(Strict{of}, more)
    case Dict{+of} Con{+value, more}:
      Value.JObj{paired(keys(Of(of), value), write(of, items(Of(of), value)))}
        <> write(Dict{of}, more)
    case End{} Con{_, more}:
      Json.obj(Nil{}) <> write(End{}, more)
    case Row{+name, +says, +presence, +of, +rest} Con{(value, others), more}:
      put(name, write(of, held(presence, Of(of), value)),
        head(write(rest, [others])))
        <> write(Row{name, says, presence, of, rest}, more)

# a value of a shape as JSON
def json(+shape: Shape, value: Of(shape)) -> Value.Json:
  head(write(shape, [value]))
