# ezschema: typed values, their JSON and its checks, from a shape declared once.
#
# A shape is what a value may be. From it come the type of its values, the
# function that makes one, its JSON, the checks of JSON that is read as one and
# its JSON schema.
#
#   def note() -> E.Shape():
#     E.named("Note", E.record([
#       E.field("id", E.whole()),
#       E.needed("text", "what to do", E.text()),
#       E.or("done", "", E.flag(), False{})]))
#
#   E.make(note())("id", 1, "text", "Water the plants", "done", False{})
#   E.parse(note(), "{\"id\":1,\"text\":\"Water the plants\"}")
#
# A record that is filled wrong doesn't compile, and JSON that doesn't fit is
# told all that is wrong with it. This file is the whole public interface;
# everything under src/ is internal, but for the laws in src/facts.bend.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./src/form.bend as Form
import ./src/number.bend as N
import ./src/shape.bend as S
import ./src/check.bend as Check
import ./src/object.bend as Object
import ./src/quick.bend as Quick
import ./src/json_schema.bend as J
import ./src/flat.bend as Flat
import ./src/facts.bend as _Facts

# --- what a value may be ---

# what a value may be
def Shape() -> Data:  # noqa: L001 re-export of the type S.Shape
  S.Shape

# the type of a shape's values: `E.Of(note())`
def Of(shape: S.Shape) -> Data:  # noqa: L001 re-export of S.Of
  S.Of(shape)

# a text
def text() -> S.Shape:  # noqa: L001 the S.Str constructor
  S.Str{}

# a text of `low` to `high` characters: `E.text.between(1, 200)`
def text.between(low: U32, high: U32) -> S.Shape:
  S.Formed{Form.Length{low, high}}

# a text that is an RFC 3339 date-time, `2026-12-30T18:00:00Z`
def date_time() -> S.Shape:
  S.Formed{Form.DateTime{}}

# one of these texts
def one_of(names: List<&2, String>) -> S.Shape:  # noqa: L001 the S.One constructor
  S.One{names}

# a whole number, 0 to 4294967295
def whole() -> S.Shape:  # noqa: L001 the S.Whole constructor
  S.Whole{0, None{}}

# a whole number from `low` to `high`
def between(low: U32, high: U32) -> S.Shape:  # noqa: L001 the S.Whole constructor
  S.Whole{low, Some{high}}

# a whole number below 0 too: 4294967295 at most either side
def integer() -> S.Shape:  # noqa: L001 the S.Signed constructor
  S.Signed{None{}, None{}}

# a whole number from `low` to `high`: `E.integer.between(E.minus(10), E.plus(10))`
def integer.between(low: N.Int, high: N.Int) -> S.Shape:
  S.Signed{Some{low}, Some{high}}

# a number, by its decimal digits
def decimal() -> S.Shape:  # noqa: L001 the S.Dec constructor
  S.Dec{}

# true or false
def flag() -> S.Shape:  # noqa: L001 the S.Flag constructor
  S.Flag{}

# a list of these
def list(of: S.Shape) -> S.Shape:  # noqa: L001 the S.Many constructor
  S.Many{of}

# one of these, or null
def nullable(of: S.Shape) -> S.Shape:  # noqa: L001 the S.Opt constructor
  S.Opt{of}

# a shape by name: a schema refers to it, and describes it once
def named(name: String, of: S.Shape) -> S.Shape:  # noqa: L001 the S.Named constructor
  S.Named{name, of}

# an object whose names are not known beforehand, with values of one shape:
# `E.map(E.text())`. A value is its members, each a name and a value, in the
# object's order; no name may come twice
def map(of: S.Shape) -> S.Shape:  # noqa: L001 the S.Dict constructor
  S.Dict{of}

# an object of any members
def object() -> S.Shape:  # noqa: L001 the S.Obj constructor
  S.Obj{}

# any value at all
def any() -> S.Shape:  # noqa: L001 the S.Any constructor
  S.Any{}

# an object with these fields
def record(fields: List<&2, S.Field>) -> S.Shape:  # noqa: L001 re-export of S.record
  S.record(fields)

# an object with these fields and no other: a member that no field names is
# refused, wherever the record stands
def record.strict(fields: List<&2, S.Field>) -> S.Shape:
  S.Strict{S.record(fields)}

# --- fields ---

# a field of a record
def Field() -> Data:  # noqa: L001 re-export of the type S.Field
  S.Field

# a field that has to be there; `says` is what its schema has of it
def needed(name: String, says: String, shape: S.Shape) -> S.Field:  # noqa: L001 the S.Field constructor
  S.Field{name, says, S.Needed{}, shape}

# a field whose name says it all
def field(name: String, shape: S.Shape) -> S.Field:  # noqa: L001 the S.Field constructor
  S.Field{name, "", S.Needed{}, shape}

# a field that may be missing or null, a Maybe
def optional(name: String, says: String, shape: S.Shape) -> S.Field:  # noqa: L001 the S.Field constructor
  S.Field{name, says, S.Optional{}, shape}

# a field that may be left out, a Maybe, but that is never read from a null:
# only a shape that takes null does, `nullable` or `any`
def omittable(name: String, says: String, shape: S.Shape) -> S.Field:  # noqa: L001 the S.Field constructor
  S.Field{name, says, S.Omittable{}, shape}

# a field that `value` stands in for when it is missing
def or(  # noqa: L001 the S.Field constructor
  name: String,
  says: String,
  +shape: S.Shape,
  value: S.Of(shape)
) -> S.Field:
  S.Field{name, says, S.Or{S.json(shape, value)}, shape}

# --- values ---

# the value of a record, each field after its name and in the order they are
# declared: `E.make(note())("id", 1, "text", "hi", "done", False{})`. Another
# name, one too many or too few, or a value of another type doesn't compile
def make(+shape: S.Shape) -> S.Makes(shape, S.Of(shape)):  # noqa: L001 re-export of S.make
  S.make(shape)

# a number by its decimal digits
def Decimal() -> Data:  # noqa: L001 re-export of the type S.Decimal
  S.Decimal

# the number with these digits: `E.digits("12.40")`
def digits(txt: String) -> S.Decimal:  # noqa: L001 the S.Decimal constructor
  S.Decimal{txt}

# a number's digits
def digits.of(number: S.Decimal) -> String:
  S.Decimal{txt} = number
  txt

# a whole number that may be below 0
def Int() -> Data:  # noqa: L001 re-export of the type N.Int
  N.Int

# this far above 0
def plus(size: U32) -> N.Int:
  N.Plus{size}

# this far below 0
def minus(size: U32) -> N.Int:
  N.minus(size)

# how far a whole number is from 0
def size(number: N.Int) -> U32:
  match number:
    case N.Plus{size}:
      size
    case N.Minus{size}:
      size

# whether a whole number is below 0
def is_below(number: N.Int) -> Bool:
  match number:
    case N.Plus{_}:
      False{}
    case N.Minus{_}:
      True{}

# whether the first whole number is less than the second
def is_less(one: N.Int, two: N.Int) -> Bool:  # noqa: L001 re-export of N.less
  N.less(one, two)

# --- writing ---

# a value as JSON: S.json of it, by loops, so a list in it may be of any length
def json(+shape: S.Shape, value: S.Of(shape)) -> Value.Json:
  Flat.json(shape, value)

# a value as the text of its JSON
def print(+shape: S.Shape, value: S.Of(shape)) -> String:
  Json.print(Flat.json(shape, value))

# --- reading ---

# what is read: `Done` with the value, or `Fail` with all that is wrong, each
# told as pydantic tells it
def Read(A: Data) -> Data:
  Result<&2, &2, List<&2, Value.Json>, A>

def read.done(-A: Data, got: Check.Read<A>) -> Read(A):
  match got:
    case Check.Good{value}:
      Done{value}
    case Check.Wrong{errors}:
      Fail{errors}

# the value that some JSON is
def read(+shape: S.Shape, value: Value.Json) -> Read(S.Of(shape)):
  read.done(S.Of(shape), Quick.value(shape, Nil{}, value))

def parse.on(
  +shape: S.Shape,
  got: Maybe<&2, Value.Json>
) -> Read(S.Of(shape)):
  match got:
    case Some{value}:
      read(shape, value)
    case None{}:
      Fail{[Check.no_json(Nil{})]}

# the value that a text of JSON is
def parse(+shape: S.Shape, txt: String) -> Read(S.Of(shape)):
  parse.on(shape, Json.parse(txt))

# --- schemas ---

# the JSON schema of a shape. A shape by name in it is a `$ref`: `refs` and the
# name, so that `refs` says where `named_schemas` are put: "#/$defs/"
def json_schema(+refs: String, shape: S.Shape) -> Value.Json:  # noqa: L001 re-export of J.json_schema
  J.json_schema(refs, shape)

# the shapes by name in a shape, each with its schema
def named_schemas(  # noqa: L001 re-export of J.named
  +refs: String,
  shape: S.Shape
) -> List<&2, Object.Member()>:
  J.named(refs, shape)
