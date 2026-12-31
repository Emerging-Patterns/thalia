# What the document says of a route's inputs is what the route does: every input
# in the path, the query, the headers or the cookies is one of the `parameters`, by its name and where it
# is, and every one in the body is one of the body's `properties`; nothing else
# is. `required` is said of exactly those that a request can't do without: a
# missing one is refused, any other is None or its default
# (laws/MissingInputs.bend); which those are, and that a record's schema has its
# fields, is ezschema's law (SchemasSayTheShapes). A body says that it takes no
# other members, as is so (laws/UnknownMembersRefused.bend).
#
# Partly proven: that the schema of a single value, such as its `enum` or
# `minimum`, says what is checked is in the words of the same shape, but not a
# law here: JSON Schema has no meaning in Bend to hold it against.
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/shape.bend as S
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/check.bend as Check
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/json_schema.bend as J
import ./defs/Documents.bend as Defs
import ../src/input.bend as I
import ../src/document.bend as D
import ../src/declared.bend as Declared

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
  for +refused: List<&2, Declared.Refusal()>
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  {Check.member(D.operation(D.Doc{verb, path, id, says, inputs, status,
    answer, refused, sends, tag}), "parameters") == Defs.unless_empty(Defs.outside(inputs))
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
    "required") == Some{Json.bool(J.is_needed(presence))}
    : Maybe<&2, Value.Json>}

# LAW: its schema is that of its shape, shown by the presence it is read by, so
# that one that may be null and may be missing says null once
law parameter_schema:
  for +place: I.Place
  for +name: String
  for +says: String
  for +presence: S.Presence
  for +shape: S.Shape
  {Check.member(D.parameter(place, S.Field{name, says, presence, shape}),
    "schema") == Some{J.shown(S.sent(presence, shape),
      J.json_schema(D.shapes(), shape))} : Maybe<&2, Value.Json>}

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
  for +refused: List<&2, Declared.Refusal()>
  for +sends: List<&2, Declared.Sent()>
  for +tag: String
  {Check.member(D.operation(D.Doc{verb, path, id, says, inputs, status,
    answer, refused, sends, tag}), "requestBody") == Defs.body_of(Defs.inside(inputs))
    : Maybe<&2, Value.Json>}
