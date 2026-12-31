# A route that compiles is declared right: each `{name}` in its path is a path
# input and each path input is in the path, no two of its path, query, cookie or
# body inputs have the same name, nor two of its header inputs, whatever letters
# it is in, nor have two fields of a record in an input or in the answer. Its path
# starts with "/", or is the "*" of `OPTIONS *`, and is not "/openapi.json",
# where the document is answered in place of any route. The only braces in it are
# those around a whole part, `{name}`, with a name in them that is not empty and
# has no brace: OpenAPI reads any other as an input too. No path input has a `?`,
# `#`, `:`, `!` or `[` in its name: tools that read OpenAPI refuse a document
# with such a one in a path. No shape in an input or in the answer, however
# deep, is named ValidationError, HTTPValidationError or HTTPRefusal: the
# document has its own shapes of a 422 and of a declared refusal under those
# names. Each such name is made of letters, digits, `.`, `-` and `_`, and is not
# empty: OpenAPI takes no other. Each path input has to be there, without a
# default, and is of a shape one text can be read as; a query, header or cookie
# input is of such a shape, or a list of one. The name of a cookie input is a
# token (RFC 9110 §5.6.2), as a cookie's name is (RFC 6265 §4.1.1): no request
# brings a cookie of another name. No text is read as any other shape, so such
# an input could never be given. For any other route a handler would have to be
# of a type that nothing is of, RouteDeclaredWrong, and the compiler shows it
# with the reason. Its status is one a reply ends with, 200 to 599: after a 1xx
# a client waits for another reply, and HTTP has no other statuses. `route` has
# to be given one the compiler can work out. So is a handler that takes other
# values than the route's inputs, or answers another, no function of the type it
# should have.
import Base
import ezhttp@0.54.0.0/src/safe.bend as Safe
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc5e55043351cdf0f8efa120da1a9b207/src/shape.bend as S
import 0xc5e55043351cdf0f8efa120da1a9b207/src/declared.bend as Shapes
import 0xc5e55043351cdf0f8efa120da1a9b207/src/check.bend as Check
import 0xc5e55043351cdf0f8efa120da1a9b207/src/facts/defs/schemas.bend as Schemas
import ./defs/Documents.bend as Documents
import ./defs/Refused.bend as Defs
import ../main.bend as T
import ../src/input.bend as I
import ../src/declared.bend as Declared

# LAW: with nothing wrong, the status is 200 to 599 and nothing else is wrong
law status_right:
  for +status: U32
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.refused(status, path, inputs, answer) == None{}
    : Maybe<&2, String>}
  ({Bool.and(U32.is_ge(status, 200), U32.is_lt(status, 600))
      == True{} : Bool}
    & {Declared.trouble(path, inputs, answer) == None{} : Maybe<&2, String>})

# LAW: the handler of a route that is declared right takes its inputs and
# answers its answer
law right_handler:
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  {T.Handler(None{}, inputs, answer)
    == I.Takes(inputs, IO(T.Reply<S.Of(answer)>)) : Type}

# LAW: that of one that is declared wrong is of a type for the reason
law wrong_handler:
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +why: String
  {T.Handler(Some{why}, inputs, answer) == T.RouteDeclaredWrong<why> : Type}

# LAW: which nothing is of
law nothing_is_wrong:
  for -why: String
  for none: T.RouteDeclaredWrong<why>
  Empty

# LAW: the inputs in a path are the path inputs
law path_right:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  ({Declared.within(Declared.slots(String.split(path, '/')),
      I.names(I.Path{}, inputs)) == True{} : Bool}
    & {Declared.within(I.names(I.Path{}, inputs),
      Declared.slots(String.split(path, '/'))) == True{} : Bool})

# LAW: no name comes twice in a place
law names_right:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  ({Shapes.distinct(Declared.slots(String.split(path, '/'))) == True{} : Bool}
    & ({Shapes.distinct(I.names(I.Path{}, inputs)) == True{} : Bool}
      & ({Shapes.distinct(I.names(I.Query{}, inputs)) == True{} : Bool}
        & ({Shapes.distinct(I.names(I.Body{}, inputs)) == True{} : Bool}
          & ({Shapes.distinct(Declared.small(I.names(I.Header{}, inputs)))
              == True{} : Bool}
            & {Shapes.distinct(I.names(I.Cookie{}, inputs)) == True{}
              : Bool})))))

# LAW: nor in a record
law records_right:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  ({Declared.proper.all(inputs) == True{} : Bool}
    & {Shapes.proper(answer) == True{} : Bool})

# LAW: the path starts with "/", or is "*"
law path_rooted:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  {Bool.or(String.starts_with(path, "/"), String.eq(path, "*")) == True{}
    : Bool}

# LAW: the path is not the document's
law path_not_document:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  {Bool.not(String.eq(path, "/openapi.json")) == True{} : Bool}

# LAW: every part of the path is braced right
law path_braced:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  {Declared.braced.all(String.split(path, '/')) == True{} : Bool}

# LAW: which is that the name in `{}` is not empty and has no brace, and any
# other part has none
law braced_parts:
  for +part: String
  for +more: List<&2, String>
  {Declared.braced.all(part <> more) == Bool.and(Bool.pick(Bool,
      Bool.and(String.starts_with(part, "{"), String.ends_with(part, "}")),
      Bool.and(Bool.not(String.is_empty(Declared.slot(part))),
        Bool.not(Bool.or(String.contains(Declared.slot(part), "{"),
          String.contains(Declared.slot(part), "}")))),
      Bool.not(Bool.or(String.contains(part, "{"),
        String.contains(part, "}")))),
    Declared.braced.all(more)) : Bool}

# LAW: the name of no path input has a character that a path of a document can't
law path_names_askable:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  {Declared.askable.all(I.names(I.Path{}, inputs)) == True{} : Bool}

# LAW: which are `?`, `#`, `:`, `!` and `[`
law askable_names:
  for +name: String
  for +more: List<&2, String>
  {Declared.askable.all(name <> more) == Bool.and(Bool.not(Bool.or(
      String.contains(name, "?"), Bool.or(String.contains(name, "#"),
        Bool.or(String.contains(name, ":"), Bool.or(String.contains(name, "!"),
          String.contains(name, "[")))))),
    Declared.askable.all(more)) : Bool}

# LAW: no shape in the answer or in an input has a name of the document's own
law shape_names_free:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  {Declared.free(List.append(&2, String, Schemas.names_in(answer),
    Documents.names_put_in(inputs))) == True{} : Bool}

# LAW: which are ValidationError, HTTPValidationError and HTTPRefusal
law free_names:
  for +name: String
  for +more: List<&2, String>
  {Declared.free(name <> more) == Bool.and(Bool.not(Bool.or(
      String.eq(name, "ValidationError"),
      Bool.or(String.eq(name, "HTTPValidationError"),
        String.eq(name, "HTTPRefusal")))),
    Declared.free(more)) : Bool}

# LAW: each name of a shape in the answer or in an input is one OpenAPI takes
law shape_names_writable:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  {Declared.writable(List.append(&2, String, Schemas.names_in(answer),
    Documents.names_put_in(inputs))) == True{} : Bool}

# LAW: which is one that is not empty
law writable_names:
  for +name: String
  for +more: List<&2, String>
  {Declared.writable(name <> more) == Bool.and(Bool.and(
      Bool.not(String.is_empty(name)),
      Declared.lettered(String.to_list(name))),
    Declared.writable(more)) : Bool}

# LAW: and has only letters, digits, `.`, `-` and `_`
law lettered_chars:
  for +char: Char
  for +more: List<&2, Char>
  {Declared.lettered(char <> more) == Bool.and(Bool.or(
      Bool.or(Char.is_alpha(char), Char.is_digit(char)),
      Bool.or(Char.is_eq(char, '.'),
        Bool.or(Char.is_eq(char, '-'), Char.is_eq(char, '_')))),
    Declared.lettered(more)) : Bool}

# LAW: each path input has to be there, and each input outside the body is of a
# shape that can be read where it is
law inputs_readable:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  ({Declared.needed.all(inputs) == True{} : Bool}
    & ({Declared.reads.all(I.Path{}, inputs) == True{} : Bool}
      & ({Declared.reads.all(I.Query{}, inputs) == True{} : Bool}
        & ({Declared.reads.all(I.Header{}, inputs) == True{} : Bool}
          & {Declared.reads.all(I.Cookie{}, inputs) == True{} : Bool}))))

# LAW: the name of each cookie input is one a cookie can have
law cookie_names_right:
  for +path: String
  for +inputs: List<&2, I.Input>
  for +answer: S.Shape
  for +sound: {Declared.trouble(path, inputs, answer) == None{}
    : Maybe<&2, String>}
  {Declared.tokens(I.names(I.Cookie{}, inputs)) == True{} : Bool}

# LAW: which is a token
law token_names:
  for +name: String
  for +more: List<&2, String>
  {Declared.tokens(name <> more) == Bool.and(Safe.token(name),
    Declared.tokens(more)) : Bool}

# LAW: a text is refused for every shape that one text can't be read as
law text_refused:
  for +shape: S.Shape
  for +txt: String
  for +way: List<&2, Value.Json>
  for +input: Value.Json
  for +proper: {Shapes.proper(shape) == True{} : Bool}
  for +other: {Declared.textual(shape) == False{} : Bool}
  {Defs.is_wrong(S.Of(shape),
    Check.field(S.Needed{}, shape, way, Some{Json.str(txt)}, input))
    == True{} : Bool}
