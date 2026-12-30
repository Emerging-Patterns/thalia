# The JSON object that a query's parameters are sent in has, under each
# parameter's name, the value that was given for it and no other, whatever the
# order they are declared in or come in in the text. One that may be missing
# and is has no member, which SQLite reads as NULL.
#
# also rests on: laws/QueriesNameWhatTheyAsk.bend, that no `:name` is without a
# parameter; ezschema's laws/RecordsFilledByName.bend, that the value after a
# name is that field's. That `?1->>'$."name"'` is the member of that name is
# SQLite's, and tested.
import Base
import ezjson@1.10.0.0/src/value.bend as Value
import 0x8251f5c9ac308ff142b1b7a93a0d70ef/src/shape.bend as S
import 0x8251f5c9ac308ff142b1b7a93a0d70ef/src/check.bend as Check
import 0x8251f5c9ac308ff142b1b7a93a0d70ef/src/declared.bend as Declared
import ./defs/Given.bend as Given

# LAW: the member of a name is the JSON of what was given for it
law member_is_given:
  for +asks: S.Shape
  for +values: S.Of(asks)
  for +name: String
  for +record: {Declared.is_record(asks) == True{} : Bool}
  for +proper: {Declared.proper(asks) == True{} : Bool}
  {Check.member(S.json(asks, values), name) == Given.given(asks, name, values)
    : Maybe<&2, Value.Json>}
