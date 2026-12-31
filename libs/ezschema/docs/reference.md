# ezschema reference

## Shapes and fields

| Shape | Its values |
| :-- | :-- |
| `text()`, `one_of(names)` | `String` |
| `text.between(1, 200)` | `String` of 1 to 200 characters |
| `date_time()` | `String`: an RFC 3339 date-time, as it was sent |
| `whole()`, `between(1, 50)` | `U32`, 0 to 4294967295 |
| `integer()`, `integer.between(E.minus(10), E.plus(10))` | `E.Int()`, as far below 0 as above |
| `decimal()` | `E.Decimal()`: its digits as they were written, `12.40` too |
| `flag()` | `Bool` |
| `list(shape)` | `List<&2, E.Of(shape)>` |
| `nullable(shape)` | `Maybe<&2, E.Of(shape)>` |
| `record(fields)`, `named(name, shape)` | `E.Of(shape)`, made with `E.make` |
| `record.strict(fields)` | as `record(fields)`, and no other member |
| `map(shape)` | `List` of `(name, E.Of(shape))`: an object of any names |
| `object()`, `any()` | ezjson's `Json` |

`text.between(least, most)` counts characters (code points), as JSON Schema's `minLength` and `maxLength` do, so `é` is one and an emoji is one, while a letter with a combining accent is two. A text that is too short is told as `string_too_short` with `ctx` `{"min_length": 1}`, one that is too long as `string_too_long` with `max_length`. Nothing is trimmed. Bounds the wrong way round compile, as those of `between` do, and no text fits them.

`date_time()` takes RFC 3339's `date-time`, `2026-12-30T18:00:00Z` or `2026-12-30t19:30:00.25+01:30`, and gives the text as it was sent. The offset has to be there, `T` and `Z` may be lower-case, a space in place of the `T` is not taken, and the date has to exist: no `02-30`, and `02-29` only in a leap year. A leap second (`:60`) is refused. What is not one is told as `datetime_parsing`.

A field is `field(name, shape)`, or `needed(name, says, shape)` with a text for
the schema, `optional(name, says, shape)`, a `Maybe`, or
`or(name, says, shape, value)` with the value that stands in for a missing one,
or `omittable(name, says, shape)`, a `Maybe` that no `null` is read as.

A missing `optional` is `None`. A `null` in one is `None` too, unless its shape is `nullable`: then it is `Some{None}`, so that `{}` and `{"due":null}` are told apart. It is written back the same way: `None` is left out, and `Some{None}` written as `null`.

An `omittable` field may be left out, and then it is `None`, but what is sent is read by its shape as it is: `{"title":null}` for `omittable("title", "", text())` is a `string_type` error, not a missing title. Its schema doesn't require it and has no `null`. Only `nullable` and `any()` take one. For a change that leaves alone what it doesn't name:

```
E.record([E.omittable("title", "", E.text.between(1, 200))])
{}                  Done, title is None
{"title":"Dune"}    Done, title is Some{"Dune"}
{"title":null}      Fail, string_type
```

A `record` that is nested in another lets members it has no field for pass. A `record.strict` refuses them as `extra_forbidden`, at the way to each, wherever it stands, and the schema says `additionalProperties: false`.

```
E.field("article", E.record.strict([E.field("title", E.text())]))
{"article":{"title":"Dune"}}            read
{"article":{"title":"Dune","titel":1}}  extra_forbidden at ["article", "titel"]
```

A record's value is a tuple of its fields' values in their order, with `Unit{}` at the end: `(title, (pages, (lent, Unit{})))`.

An `E.Int()` is `plus(size)` or `minus(size)`; `size`, `is_below` and `is_less` ask it. An `E.Decimal()` is `digits("12.40")`, and `digits.of` gives them back.

## Kinds of errors

Each error's `type` is its kind. A program tells errors apart by it; `msg` is for people and may be worded anew.

| Kind | What is wrong |
| :-- | :-- |
| `missing` | a field that has to be there isn't |
| `json_invalid` | the text is no JSON |
| `string_type`, `int_type`, `float_type`, `bool_type`, `list_type`, `dict_type`, `model_attributes_type` | not a text, a whole number, a decimal number, a flag, a list, an `object()` or `map`, a record |
| `int_parsing`, `float_parsing`, `bool_parsing`, `datetime_parsing` | a value that can't be read as a whole number, a decimal number, a flag, a date-time |
| `int_from_float` | a number with a fraction where a whole one is due |
| `greater_than_equal`, `less_than_equal` | a number below its least, above its most |
| `string_too_short`, `string_too_long` | a text of too few, of too many characters |
| `enum` | a text that is none of the shape's names |
| `extra_forbidden` | a member that a strict record has no field for |
| `duplicate_forbidden` | a name that came twice |

## Writing and reading

| | |
| :-- | :-- |
| `json(shape, value)` | the value as ezjson's `Json` |
| `print(shape, value)` | the text of that |
| `read(shape, json)` | the value that some JSON is, `E.Read(E.Of(shape))` |
| `parse(shape, text)` | the value that a text of JSON is |

`E.Read(A)` is Base's `Result`: `Done{value}`, or `Fail{errors}` with everything that is wrong. An error has the form pydantic's have, an object with its `type`, `loc`, `msg` and `input`:

```
{"type":"missing","loc":["pages"],"msg":"Field required","input":{"title":"Emma"}}
```

A text that holds a number or a flag is taken for one: `"2"` for a whole number is 2.

An object that a record is read from may not have the name of a field twice, at any depth: the second is an error of type `duplicate_forbidden`, with the way to the name and its value. Names are compared as they are read, so `"a"` and `"\u0061"` are one. A name that no field has may come as often as it likes. A `map` takes any names, which the client chooses, and costs more to read than a list (1 MB of 100,000 names took 0.7 s, as a list 0.1 s). Each name comes once: the second is refused the same way, after what is wrong with the values, and a value made with a name twice doesn't fit its shape. What is read as `object()` or `any()` is handed on as it came, repeats and all.

## Schemas

`json_schema(refs, shape)` is the JSON schema of a shape (2020-12). A shape by name in it is a `$ref` of `refs` and the name, and `named_schemas(refs, shape)` has each of those with its name:

```
E.json_schema("#/$defs/", book())      {"$ref":"#/$defs/Book"}
E.named_schemas("#/$defs/", book())    [("Book", {"type":"object","properties":{..},"required":["title","pages"]})]
```

## What doesn't compile

A record is filled by its fields' names. Two that are swapped, one left out or
one typed wrong are errors:

```
E.make(book())("pages", 412, "title", "Dune", "lent", False{})
- expected : a function type
- observed : TheNextFieldIs<"title", "pages">
```

## Proofs that go on from here

A proof in another package can use the guarantees of reading and writing: they are in [src/facts.bend](../src/facts.bend) with their proofs, beside the files they are about. The entry imports them, so they come with the package.

## Guarantees and limits

Each line is a file under [laws/](../laws/), said for every shape and every value, and proven by the file of the same name under [proofs/](../proofs/) (`bend PROOF.bend` prints `ALL PROOFS CHECK`).

| | Law |
| :-- | :-- |
| **What is read** | |
| Bounds, names and numbers hold for whatever is read | [ReadValuesFit](../laws/ReadValuesFit.bend) |
| JSON that fits as it is takes a quicker way that reads the same | [QuickReadingIsReading](../laws/QuickReadingIsReading.bend) |
| A text is read as the JSON in it | [TextsAreParsed](../laws/TextsAreParsed.bend) |
| A missing optional is `None`, a missing default the default | [MissingFields](../laws/MissingFields.bend) |
| A record with a field's name twice is refused | [RepeatedNamesAreRefused](../laws/RepeatedNamesAreRefused.bend) |
| A text is of its length, or a date-time, exactly when it is taken | [TextsFitTheirForm](../laws/TextsFitTheirForm.bend), [DateTimesAreRfc3339](../laws/DateTimesAreRfc3339.bend) |
| A text is read as the number it says | [TextsAreReadAsNumbers](../laws/TextsAreReadAsNumbers.bend) |
| Whole numbers go below 0 and never run over | [NumbersBelowZero](../laws/NumbersBelowZero.bend) |
| A number has a fraction only when it has one, however large its exponent | [LongNumbersAreWhole](../laws/LongNumbersAreWhole.bend) |
| **What is told** | |
| Everything that is wrong, and nothing when all fits | [WrongValuesAreTold](../laws/WrongValuesAreTold.bend) |
| In pydantic's words | [ErrorsSayWhatIsWrong](../laws/ErrorsSayWhatIsWrong.bend) |
| **What is written** | |
| What is written and read again is the same value | [WrittenValuesReadBack](../laws/WrittenValuesReadBack.bend) |
| So is any value at all of a shape without bounds | [SureShapesReadBack](../laws/SureShapesReadBack.bend) |
| The JSON of each shape, word for word | [ValuesAreWrittenAsJson](../laws/ValuesAreWrittenAsJson.bend) |
| The schema of each shape, word for word | [SchemasSayTheShapes](../laws/SchemasSayTheShapes.bend) |
| No name is in an object twice | [NamesComeOnce](../laws/NamesComeOnce.bend) |
| **What compiles** | |
| A record has each value in the field it was named for | [RecordsFilledByName](../laws/RecordsFilledByName.bend) |

Limits:

- `one_of` gives a `String`. Its names are checked in all that is read, not by the compiler.
- Two values have no JSON of their own: a null inside a `nullable`, or inside an `optional` whose shape isn't nullable (an `any` that holds one), which reads as none, and a `-0`, which `minus` never makes.
- That a schema takes exactly the values that are read is not proven: JSON Schema has no meaning in Bend to hold it against.
