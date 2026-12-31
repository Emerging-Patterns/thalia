# A text of a form is read as itself exactly when it has the form, and is told
# what it lacks otherwise: a text of `low` to `high` characters (code points, as
# JSON Schema's `minLength` and `maxLength` count them) as `string_too_short` or
# `string_too_long`, with the bound under `ctx`; a date-time as
# `datetime_parsing` (which texts are one: laws/DateTimesAreRfc3339.bend). What
# is no text at all is told as `string_type`. Bounds the wrong way round are not
# refused when compiled, as those of `between` are not: no text fits them.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ../src/check.bend as Check
import ../src/form.bend as Form
import ../src/number.bend as N

# LAW: a length is within the bounds exactly when the count of characters is
law length_within:
  for +text: String
  for +low: U32
  for +high: U32
  {Form.holds(Form.Length{low, high}, text)
    == Bool.and(Bool.not(Nat.is_lt(String.length(text), U32.to_nat(low))),
      Bool.not(Nat.is_gt(String.length(text), U32.to_nat(high)))) : Bool}

# LAW: a text of its form is read as it is
law fits_read:
  for +form: Form.Form
  for +text: String
  for +way: List<&2, Value.Json>
  for +fits: {Form.holds(form, text) == True{} : Bool}
  {Check.formed(form, Check.At{way, Json.str(text)}) == Check.Good{text} : Check.Read<String>}

# LAW: one with fewer characters than the least is too short
law short_told:
  for +text: String
  for +low: U32
  for +high: U32
  for +way: List<&2, Value.Json>
  for +short: {Nat.is_lt(String.length(text), U32.to_nat(low)) == True{} : Bool}
  {Check.formed(Form.Length{low, high}, Check.At{way, Json.str(text)})
    == Check.Wrong{[Check.wrong("string_too_short", way,
      "String should have at least " ++ N.digits(low) ++ Check.characters(low), Json.str(text),
      [("ctx", Json.obj([("min_length", Json.num(N.digits(low)))]))])]} : Check.Read<String>}

# LAW: one with more than the most, and not too few, is too long
law long_told:
  for +text: String
  for +low: U32
  for +high: U32
  for +way: List<&2, Value.Json>
  for +enough: {Nat.is_lt(String.length(text), U32.to_nat(low)) == False{} : Bool}
  for +long: {Nat.is_gt(String.length(text), U32.to_nat(high)) == True{} : Bool}
  {Check.formed(Form.Length{low, high}, Check.At{way, Json.str(text)})
    == Check.Wrong{[Check.wrong("string_too_long", way,
      "String should have at most " ++ N.digits(high) ++ Check.characters(high), Json.str(text),
      [("ctx", Json.obj([("max_length", Json.num(N.digits(high)))]))])]} : Check.Read<String>}

# LAW: a text that is no date-time is told so
law no_date_time_told:
  for +text: String
  for +way: List<&2, Value.Json>
  for +not: {Form.date_time(text) == False{} : Bool}
  {Check.formed(Form.DateTime{}, Check.At{way, Json.str(text)})
    == Check.Wrong{[Check.wrong("datetime_parsing", way, "Input should be a valid datetime, in RFC 3339 form",
      Json.str(text), Nil{})]} : Check.Read<String>}

# LAW: what is no text is told as no string
law no_text_told:
  for +form: Form.Form
  for +way: List<&2, Value.Json>
  for +json: Value.Json
  for +no: {Json.as_str(json) == None{} : Maybe<&2, String>}
  {Check.formed(form, Check.At{way, json})
    == Check.Wrong{[Check.wrong("string_type", way, "Input should be a valid string", json, Nil{})]}
    : Check.Read<String>}
