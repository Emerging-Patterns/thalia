# thalia

HTTP APIs in JSON for [Bend 2](https://github.com/bendlang/bend), declared once.

## What it guarantees

The list below was written before the code. Each line is one file under
`laws/`, for every shape, every list of routes and every request, not by
example, and is proven by the file of the same name under `proofs/`.

| Guarantee | Law |
| :-- | :-- |
| What is written and read again is the same value | WrittenValuesReadBack |
| A value that was read fits its shape: bounds, names, numbers | ReadValuesFit |
| What doesn't fit is told, field by field; what fits tells nothing | WrongValuesAreTold |
| A handler runs only when every input fits, on exactly those values | HandlersGetOnlyWhatFits |
| A missing optional is None, a missing default is the default, a missing needed input is told | MissingInputs |
| A member of a body that no input is for is refused | UnknownMembersRefused |
| The parts of a path are always there for the inputs that name them | PathInputsAreGiven |
| The first route of a path and method answers; 405 exactly when the path is known under other methods only; 404 when it isn't known | FirstRouteAnswers |
| HEAD is answered as GET | HeadIsAnsweredAsGet |
| An answer that doesn't fit its shape is not sent | AnswersFitTheirShape |
| The document has exactly the declared routes | DocumentHoldsTheRoutes |
| The document has exactly a route's inputs, and says `required` for exactly those that are | DocumentTellsTheInputs |
