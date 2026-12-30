# What the document says of a route's inputs is what the route does: every input
# in the path or the query is one of the `parameters`, by its name and where it
# is, and every one in the body is one of the body's `properties`; nothing else
# is. `required` is said of exactly those that a request can't do without: a
# missing one is refused, any other is None or its default
# (laws/MissingInputs.bend). A body says that it takes no other members, as is so
# (laws/UnknownMembersRefused.bend).
#
# Partly proven: that the schema of a single value, such as its `enum` or
# `minimum`, says what is checked is in the words of the same shape, but not a
# law here: JSON Schema has no meaning in Bend to hold it against.
import Base
import ezjson@1.8.0.0/main.bend as Json
import ezjson@1.8.0.0/src/value.bend as Value
import ./defs/Documents.bend as Defs
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/input.bend as I
import ../src/document.bend as D

# LAW: the parameters are the inputs outside the body, in their order; without
# any there is no such member
law parameters_told:
  for +verb: String
  for +path: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  {Check.member(D.operation(D.Doc{verb, path, id, says, inputs, status,
    answer}), "parameters") == Defs.unless_empty(Defs.outside(inputs))
    : Maybe<&2, Value.Json>}

# LAW: a parameter has its name
law parameter_name:
  for +place: I.Place
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +shape: S.Shape
  {Check.member(D.parameter(place, S.Field{name, says, presence, shape}),
    "name") == Some{Json.str(name)} : Maybe<&2, Value.Json>}

# LAW: and where it is
law parameter_in:
  for +place: I.Place
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +shape: S.Shape
  {Check.member(D.parameter(place, S.Field{name, says, presence, shape}), "in")
    == Some{Json.str(I.place.name(place))} : Maybe<&2, Value.Json>}

# LAW: and whether it is needed
law parameter_required:
  for +place: I.Place
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +shape: S.Shape
  {Check.member(D.parameter(place, S.Field{name, says, presence, shape}),
    "required") == Some{Json.bool(D.is_needed(presence))}
    : Maybe<&2, Value.Json>}

# LAW: which one with a default is not, nor an optional
law needed_is:
  for value: Value.Json
  ({D.is_needed(S.Needed{}) == True{} : Bool}
    & ({D.is_needed(S.Optional{}) == False{} : Bool}
      & {D.is_needed(S.Or{value}) == False{} : Bool}))

# LAW: the body has the inputs in it as its properties, those that are needed as
# required, and no others; without any there is no body
law body_told:
  for +verb: String
  for +path: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  {Check.member(D.operation(D.Doc{verb, path, id, says, inputs, status,
    answer}), "requestBody") == Defs.body_of(Defs.inside(inputs))
    : Maybe<&2, Value.Json>}

# LAW: so has the schema of a record its fields
law record_told:
  for +fields: List<&2, S.Field>
  {D.schema(S.record(fields)) == Defs.record_of(fields, Value.JNil{})
    : Value.Json}
