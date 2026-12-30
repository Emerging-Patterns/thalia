# A path and a query have nothing but texts, so a number that is written as a
# text is read as that number, and `true` and `false` as those: a request for
# `/models/7?limit=20` gives 7 and 20 to a handler that asks for whole numbers.
# So it is in a body too, as in FastAPI. Spaces around a number are no part of
# it.
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ./defs/Values.bend as Values
import ../src/number.bend as N
import ../src/shape.bend as S
import ../src/check.bend as Check

# LAW: a whole number's digits, as a text, are read as it
law whole_text:
  for +low: U32
  for +high: Maybe<&2, U32>
  for +value: U32
  for +way: List<&2, Value.Json>
  for +fit: {Values.fit(S.Whole{low, high}, [value]) == True{} : Bool}
  {Check.read(S.Whole{low, high}, [Check.At{way, Json.str(N.digits(value))}])
    == Check.Good{[value]} : Check.Read<List<&2, U32>>}

# LAW: so are those of one that may be below 0
law signed_text:
  for +low: Maybe<&2, N.Int>
  for +high: Maybe<&2, N.Int>
  for +value: N.Int
  for +way: List<&2, Value.Json>
  for +fit: {Values.fit(S.Signed{low, high}, [value]) == True{} : Bool}
  for +plain: {Values.plain(S.Signed{low, high}, [value]) == True{} : Bool}
  {Check.read(S.Signed{low, high}, [Check.At{way, Json.str(N.show(value))}])
    == Check.Good{[value]} : Check.Read<List<&2, N.Int>>}

# LAW: and any number's, when there are no spaces around them
law decimal_text:
  for +digits: String
  for +way: List<&2, Value.Json>
  for +fit: {Values.fit(S.Dec{}, [S.Decimal{digits}]) == True{} : Bool}
  for +bare: {String.trim(digits) == digits : String}
  {Check.read(S.Dec{}, [Check.At{way, Json.str(digits)}])
    == Check.Good{[S.Decimal{digits}]} : Check.Read<List<&2, S.Decimal>>}

# LAW: `true` and `false` are read as those
law flag_text:
  for +way: List<&2, Value.Json>
  ({Check.read(S.Flag{}, [Check.At{way, Json.str("true")}])
      == Check.Good{[True{}]} : Check.Read<List<&2, Bool>>}
    & {Check.read(S.Flag{}, [Check.At{way, Json.str("false")}])
      == Check.Good{[False{}]} : Check.Read<List<&2, Bool>>})
