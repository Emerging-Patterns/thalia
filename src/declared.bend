# Whether a route is declared right. What is wrong shows in the error of the
# compiler, so that a route there is has none of it.
import Base
import ./headers.bend as Headers
import ezhttp@0.62.0.0/src/safe.bend as Safe
import 0x0dcd635e47a96b010e60ca265118e226/src/shape.bend as S
import 0x0dcd635e47a96b010e60ca265118e226/src/declared.bend as Shapes
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/defs/schemas.bend as Names
import ./input.bend as I
import ./value.bend as V

# whether every text of one list is in the other
def within(some: List<&2, String>, +all: List<&2, String>) -> Bool:
  match some:
    case Nil{}:
      True{}
    case Con{+name, more}:
      Bool.and(Shapes.has(name, all), within(more, all))

# --- shapes ---

# whether the shapes of these inputs are
def proper.all(inputs: List<&2, I.Input>) -> Bool:
  match inputs:
    case Nil{}:
      True{}
    case Con{I.Input{_, S.Field{_, _, _, shape}}, more}:
      Bool.and(Shapes.proper(shape), proper.all(more))

# the names of the shapes in these inputs
def titles(inputs: List<&2, I.Input>) -> List<&2, String>:
  match inputs:
    case Nil{}:
      Nil{}
    case Con{I.Input{_, S.Field{_, _, _, shape}}, more}:
      List.append(&2, String, Names.names_in(shape), titles(more))

# whether no shape has a name that the document's own have, those of what a
# 422 and a declared refusal answer with
def free(names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      True{}
    case Con{+name, more}:
      Bool.and(Bool.not(Bool.or(String.eq(name, "ValidationError"),
        Bool.or(String.eq(name, "HTTPValidationError"),
          String.eq(name, "HTTPRefusal")))), free(more))

# whether these are all letters, digits, `.`, `-` or `_`
def lettered(chars: List<&2, Char>) -> Bool:
  match chars:
    case Nil{}:
      True{}
    case Con{+char, more}:
      Bool.and(Bool.or(Bool.or(Char.is_alpha(char), Char.is_digit(char)),
        Bool.or(Char.is_eq(char, '.'),
          Bool.or(Char.is_eq(char, '-'), Char.is_eq(char, '_')))),
        lettered(more))

# whether each of these can be the name of a shape in a document: OpenAPI takes
# no other names there, and none that is empty
def writable(names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      True{}
    case Con{+name, more}:
      Bool.and(Bool.and(Bool.not(String.is_empty(name)),
        lettered(String.to_list(name))), writable(more))

# --- defaults ---

# whether a field's default, if it has one, is a JSON value where its shape may
# hold one that isn't. The default of any other shape isn't looked at, so it may
# be one the compiler can't see
def valued(presence: S.Presence, shape: S.Shape) -> Bool:
  match presence:
    case S.Or{value}:
      V.fit(V.loose(shape), value)
    case _:
      True{}

# whether that is so of every default in a shape
def written(shape: S.Shape) -> Bool:
  match shape:
    case S.Many{of}:
      written(of)
    case S.Dict{of}:
      written(of)
    case S.Opt{of}:
      written(of)
    case S.Named{_, of}:
      written(of)
    case S.Strict{of}:
      written(of)
    case S.Row{_, _, presence, +of, rest}:
      Bool.and(Bool.and(valued(presence, of), written(of)), written(rest))
    case _:
      True{}

# whether it is so of every default of these inputs
def written.all(inputs: List<&2, I.Input>) -> Bool:
  match inputs:
    case Nil{}:
      True{}
    case Con{I.Input{_, S.Field{_, _, presence, +shape}}, more}:
      Bool.and(Bool.and(valued(presence, shape), written(shape)),
        written.all(more))

# --- what can be read ---

# whether a part of a path is always there for an input like this one: none
# that may be missing, or has a default, is in a path
def needed(presence: S.Presence) -> Bool:
  match presence:
    case S.Needed{}:
      True{}
    case _:
      False{}

# whether one text can be read as this shape: no list and no record can
def textual(shape: S.Shape) -> Bool:
  match shape:
    case S.Str{}:
      True{}
    case S.One{_}:
      True{}
    case S.Formed{_}:
      True{}
    case S.Whole{_, _}:
      True{}
    case S.Signed{_, _}:
      True{}
    case S.Dec{}:
      True{}
    case S.Flag{}:
      True{}
    case S.Any{}:
      True{}
    case S.Opt{of}:
      textual(of)
    case S.Named{_, of}:
      textual(of)
    case _:
      False{}

# whether what a query or the headers have for a name can be read as this
# shape: a list is all of their texts, anything else the last one
def listable(shape: S.Shape) -> Bool:
  match shape:
    case S.Many{of}:
      textual(of)
    case S.Opt{of}:
      listable(of)
    case S.Named{_, of}:
      listable(of)
    case +other:
      textual(other)

# whether an input in this place can be read as this shape
def reads(place: I.Place, shape: S.Shape) -> Bool:
  match place:
    case I.Path{}:
      textual(shape)
    case I.Body{}:
      True{}
    case _:
      listable(shape)

# whether each input in that place can be read
def reads.all(+from: I.Place, inputs: List<&2, I.Input>) -> Bool:
  match inputs:
    case Nil{}:
      True{}
    case Con{I.Input{place, S.Field{_, _, _, shape}}, more}:
      Bool.and(Bool.or(Bool.not(I.same(place, from)), reads(from, shape)),
        reads.all(from, more))

# whether each path input is always there
def needed.all(inputs: List<&2, I.Input>) -> Bool:
  match inputs:
    case Nil{}:
      True{}
    case Con{I.Input{place, S.Field{_, _, presence, _}}, more}:
      Bool.and(Bool.or(Bool.not(I.same(place, I.Path{})), needed(presence)),
        needed.all(more))

# whether each of these is a token, as the name of a cookie is
def tokens(names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      True{}
    case Con{+name, more}:
      Bool.and(Safe.token(name), tokens(more))

# --- a path ---

# whether a part of a path is an input: `{id}`
def is_slot(+part: String) -> Bool:
  Bool.and(String.starts_with(part, "{"), String.ends_with(part, "}"))

# its name
def slot(+part: String) -> String:
  String.take(String.drop(part, 1n), Nat.sub(String.length(part), 2n))

# the names of the inputs in a path
def slots(parts: List<&2, String>) -> List<&2, String>:
  match parts:
    case Nil{}:
      Nil{}
    case Con{+part, more}:
      I.with(String, is_slot(part), slot(part), slots(more))

# whether a text has no brace in it
def plain(+text: String) -> Bool:
  Bool.not(Bool.or(String.contains(text, "{"), String.contains(text, "}")))

# whether a part of a path has no brace but those around the name of an input,
# which is not empty
def braced(+part: String) -> Bool:
  Bool.pick(Bool, is_slot(part),
    Bool.and(Bool.not(String.is_empty(slot(part))), plain(slot(part))),
    plain(part))

# whether each part of a path is like that
def braced.all(parts: List<&2, String>) -> Bool:
  match parts:
    case Nil{}:
      True{}
    case Con{part, more}:
      Bool.and(braced(part), braced.all(more))

# whether a path can be asked: it starts at the root, or is the `*` of
# `OPTIONS *`
def rooted(+path: String) -> Bool:
  Bool.or(String.starts_with(path, "/"), String.eq(path, "*"))

# whether the name of each input of a path is one the document can have in it:
# `?` and `#` end a path in an address, and tools that read OpenAPI take `:`,
# `!` and `[` for the start of something else
def askable.all(names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      True{}
    case Con{+name, more}:
      Bool.and(Bool.not(Bool.or(String.contains(name, "?"),
        Bool.or(String.contains(name, "#"), Bool.or(String.contains(name, ":"),
          Bool.or(String.contains(name, "!"), String.contains(name, "[")))))),
        askable.all(more))

# --- a route ---

# the first thing that is wrong, if one is
def first(
  checks: List<&2, Sigma<&2, &2, Bool, _ => String>>
) -> Maybe<&2, String>:
  match checks:
    case Nil{}:
      None{}
    case Con{(True{}, _), more}:
      first(more)
    case Con{(False{}, why), _}:
      Some{why}

# these texts in small letters
def small(texts: List<&2, String>) -> List<&2, String>:
  match texts:
    case Nil{}:
      Nil{}
    case Con{txt, more}:
      String.to_lower(txt) <> small(more)

# the last of `checks`: what has to be so of the cookie inputs
def checks.cookies(
  +inputs: List<&2, I.Input>
) -> List<&2, Sigma<&2, &2, Bool, _ => String>>:
  [(Shapes.distinct(I.names(I.Cookie{}, inputs)),
      "two cookie inputs have the same name"),
    (tokens(I.names(I.Cookie{}, inputs)),
      "a cookie input's name is empty or has a character that a cookie's name can't"),
    (reads.all(I.Cookie{}, inputs),
      "a cookie input is a record or a list of lists or records, but cookies are texts")]

# what has to be so of a route of this path, with these inputs and this
# answer, and what is wrong when it isn't
def checks(
  +path: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape
) -> List<&2, Sigma<&2, &2, Bool, _ => String>>:
  +slots = slots(String.split(path, '/'))
  +named = I.names(I.Path{}, inputs)
  List.append(&2, Sigma<&2, &2, Bool, _ => String>, [(within(slots, named), "a {name} in the path has no path input"),
    (within(named, slots), "a path input has no {name} in the path"),
    (Shapes.distinct(slots), "a {name} comes twice in the path"),
    (Shapes.distinct(named), "two path inputs have the same name"),
    (Shapes.distinct(I.names(I.Query{}, inputs)),
      "two query inputs have the same name"),
    (Shapes.distinct(I.names(I.Body{}, inputs)),
      "two body inputs have the same name"),
    (Shapes.distinct(small(I.names(I.Header{}, inputs))),
      "two header inputs have the same name"),
    (proper.all(inputs), "a record in an input has two fields of one name"),
    (Shapes.proper(answer), "a record in the answer has two fields of one name"),
    (rooted(path), "the path does not start with a /"),
    (needed.all(inputs),
      "a path input is optional or has a default, but a path part is always there"),
    (reads.all(I.Path{}, inputs),
      "a path input is a list or a record, but a path part is one text"),
    (reads.all(I.Query{}, inputs),
      "a query input is a record or a list of lists or records, but a query is texts"),
    (reads.all(I.Header{}, inputs),
      "a header input is a record or a list of lists or records, but headers are texts"),
    (Bool.not(String.eq(path, "/openapi.json")),
      "/openapi.json is where the document is, so a route there is not asked"),
    (braced.all(String.split(path, '/')),
      "a brace in the path is not around the whole name of an input"),
    (askable.all(named),
      "a path input has a ?, #, :, ! or [ in its name, which the document can't have"),
    (free(List.append(&2, String, Names.names_in(answer), titles(inputs))),
      "ValidationError, HTTPValidationError and HTTPRefusal are the document's own shapes"),
    (writable(List.append(&2, String, Names.names_in(answer), titles(inputs))),
      "a shape's name is empty or has more than letters, digits, ., - and _"),
    (written.all(inputs), "a default of an input is no JSON value"),
    (written(answer), "a default in the answer is no JSON value")], checks.cookies(inputs))

# --- the same for a route that is right, without a list ---
#
# A server looks at the declaration of the route that is asked for every
# request, and the list of `checks` with its messages is work that a right
# route has no use for. So `fine` says yes or no first, and the list is only
# made when it says no. A yes is sure: `checks` holds nothing that is wrong
# then (proofs/lemmas/Fine.bend). A no need not be

# what a part of a path is: text with no brace, the name of an input in braces,
# or something else
type Part is Data:
  Lit{}
  Slot{name: String}
  Bad{}

# whether a text's next character is this one
def opens(text: String, char: Char) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{first, _}:
      Char.is_eq(first, char)

# whether a text has no brace in it, in one walk
def clean(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{+char, more}:
      Bool.and(Bool.not(Char.is_eq(char, '{')),
        Bool.and(Bool.not(Char.is_eq(char, '}')), clean(more)))

# a name with a character before it
def kept(char: Char, part: Part) -> Part:
  match part:
    case Slot{name}:
      Slot{SCon{char, name}}
    case _:
      Bad{}

# what follows the `{` of a part: a name with no brace and then a `}`, which
# ends it. `close` and `open` are whether the next character is a `}` or a `{`
def inner(text: String, close: Bool, open: Bool) -> Part:
  match text close open:
    case SCon{_, SNil{}} True{} False{}:
      Slot{""}
    case SCon{+char, +rest} False{} False{}:
      kept(char, inner(rest, opens(rest, '}'), opens(rest, '{')))
    case _ _ _:
      Bad{}

# an input has a name
def filled(part: Part) -> Part:
  match part:
    case Slot{SCon{char, name}}:
      Slot{SCon{char, name}}
    case _:
      Bad{}

# text with no brace
def literal(is_clean: Bool) -> Part:
  match is_clean:
    case True{}:
      Lit{}
    case False{}:
      Bad{}

# what a part is, by whether it starts with a `{`
def classed(brace: Bool, part: String) -> Part:
  match brace part:
    case True{} SCon{_, +rest}:
      filled(inner(rest, opens(rest, '}'), opens(rest, '{')))
    case True{} SNil{}:
      Bad{}
    case False{} text:
      literal(clean(text))

# what a part of a path is
def classify(+part: String) -> Part:
  classed(opens(part, '{'), part)

# whether the parts of a path are all right, and the names of their inputs
type Walked is Data:
  Walked{right: Bool, names: List<&2, String>}

# one part more
def added(part: Part, walked: Walked) -> Walked:
  match part walked:
    case Lit{} Walked{right, names}:
      Walked{right, names}
    case Slot{name} Walked{right, names}:
      Walked{right, name <> names}
    case Bad{} Walked{_, names}:
      Walked{False{}, names}

# the parts of a path, walked once: what `slots` and `braced.all` say of them
def walk(parts: List<&2, String>) -> Walked:
  match parts:
    case Nil{}:
      Walked{True{}, Nil{}}
    case Con{+part, more}:
      added(classify(part), walk(more))

# the checks, each as `checks` has it, but for the parts of the path, which are
# given, and for whether the braces are right, which the walk has said
def fine.rest(
  +path: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape,
  braces: Bool,
  +slots: List<&2, String>,
  +named: List<&2, String>,
  +shapes: List<&2, String>
) -> Bool:
  Bool.and(within(slots, named),
  Bool.and(within(named, slots),
  Bool.and(Shapes.distinct(slots),
  Bool.and(Shapes.distinct(named),
  Bool.and(Shapes.distinct(I.names(I.Query{}, inputs)),
  Bool.and(Shapes.distinct(I.names(I.Body{}, inputs)),
  Bool.and(Shapes.distinct(small(I.names(I.Header{}, inputs))),
  Bool.and(proper.all(inputs),
  Bool.and(Shapes.proper(answer),
  Bool.and(rooted(path),
  Bool.and(needed.all(inputs),
  Bool.and(reads.all(I.Path{}, inputs),
  Bool.and(reads.all(I.Query{}, inputs),
  Bool.and(reads.all(I.Header{}, inputs),
  Bool.and(Bool.not(String.eq(path, "/openapi.json")),
  Bool.and(braces,
  Bool.and(askable.all(named),
  Bool.and(free(shapes),
  Bool.and(writable(shapes),
  Bool.and(written.all(inputs),
  Bool.and(written(answer),
  Bool.and(Shapes.distinct(I.names(I.Cookie{}, inputs)),
  Bool.and(tokens(I.names(I.Cookie{}, inputs)),
  Bool.and(reads.all(I.Cookie{}, inputs), True{}))))))))))))))))))))))))

# whether nothing is wrong, by what the walk of the path says
def fine.on(
  walked: Walked,
  +path: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape
) -> Bool:
  match walked:
    case Walked{right, names}:
      Bool.and(right, fine.rest(path, inputs, answer, True{}, names,
        I.names(I.Path{}, inputs),
        List.append(&2, String, Names.names_in(answer), titles(inputs))))

# whether nothing is wrong with such a route
def fine(
  +path: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape
) -> Bool:
  fine.on(walk(String.split(path, '/')), path, inputs, answer)

# what is wrong, looked for only when `fine` doesn't say that nothing is
def trouble.on(
  is_fine: Bool,
  +path: String,
  +inputs: List<&2, I.Input>,
  answer: S.Shape
) -> Maybe<&2, String>:
  match is_fine:
    case True{}:
      None{}
    case False{}:
      first(checks(path, inputs, answer))

# what is wrong with such a route
def trouble(
  +path: String,
  +inputs: List<&2, I.Input>,
  +answer: S.Shape
) -> Maybe<&2, String>:
  trouble.on(fine(path, inputs, answer), path, inputs, answer)

# --- refusals of a route's own ---

# a refusal a route says it has: its status and what the document says of it
def Refusal() -> Data:
  Sigma<&2, &2, U32, _ => String>

# the statuses of some refusals
def codes(refused: List<&2, Refusal()>) -> List<&2, U32>:
  match refused:
    case Nil{}:
      Nil{}
    case Con{(status, _), more}:
      status <> codes(more)

# whether each is that of a client's error or a server's, 400 to 599
def refusing(statuses: List<&2, U32>) -> Bool:
  match statuses:
    case Nil{}:
      True{}
    case Con{+status, more}:
      Bool.and(Bool.and(U32.is_ge(status, 400), U32.is_lt(status, 600)),
        refusing(more))

# whether a status is one of these
def among(+status: U32, statuses: List<&2, U32>) -> Bool:
  match statuses:
    case Nil{}:
      False{}
    case Con{one, more}:
      Bool.or(U32.is_eq(one, status), among(status, more))

# whether none of these comes twice
def single(statuses: List<&2, U32>) -> Bool:
  match statuses:
    case Nil{}:
      True{}
    case Con{+status, +more}:
      Bool.and(Bool.not(among(status, more)), single(more))

# whether a route has no inputs, and so no 422 of its own in the document
def unasked(inputs: List<&2, I.Input>) -> Bool:
  match inputs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# the reason of the first of these that doesn't hold. Only its own is made
def misrefused.on(
  errors: Bool,
  other: Bool,
  unclaimed: Bool,
  once: Bool
) -> Maybe<&2, String>:
  match errors other unclaimed once:
    case False{} _ _ _:
      Some{"a refusal's status is not 400 to 599"}
    case True{} False{} _ _:
      Some{"a refusal has the status of the route's own answer"}
    case True{} True{} False{} _:
      Some{"422 is the answer to a request that doesn't fit, so a route with inputs can't declare it"}
    case True{} True{} True{} False{}:
      Some{"a refusal's status is declared twice"}
    case True{} True{} True{} True{}:
      None{}

# what is wrong with the refusals of a route of this status and these inputs
def misrefused(
  refused: List<&2, Refusal()>,
  +status: U32,
  inputs: List<&2, I.Input>
) -> Maybe<&2, String>:
  +statuses = codes(refused)
  misrefused.on(refusing(statuses), Bool.not(among(status, statuses)),
    Bool.or(unasked(inputs), Bool.not(among(422, statuses))), single(statuses))

# --- a status ---

# whether a reply of this status ends an exchange: 200 to 599. After a 1xx a
# client waits for another reply (RFC 9110 §15.2), and HTTP has no others
def is_status(+status: U32) -> Bool:
  Bool.and(U32.is_ge(status, 200), U32.is_lt(status, 600))

# whether HTTP gives a reply of this status no body (RFC 9110 §15.3.5,
# §15.3.6, §15.4.5)
def bodiless(+status: U32) -> Bool:
  Bool.or(U32.is_eq(status, 204),
    Bool.or(U32.is_eq(status, 205), U32.is_eq(status, 304)))

# what is wrong with a route, unless its status is one and nothing else is
def status.first(
  is_one: Bool,
  trouble: Maybe<&2, String>
) -> Maybe<&2, String>:
  match is_one:
    case True{}:
      trouble
    case False{}:
      Some{"the status is not one that ends an exchange, which are 200 to 599"}

# what is wrong with a route of this status, path, inputs and answer
def refused(
  status: U32,
  +path: String,
  +inputs: List<&2, I.Input>,
  answer: S.Shape
) -> Maybe<&2, String>:
  status.first(is_status(status), trouble(path, inputs, answer))

# --- the headers of a route's answers ---

# a header a route says an answer has: under which status, its name and what
# the document says of it
def Sent() -> Data:
  Sigma<&2, &2, U32, _ => Sigma<&2, &2, String, _ => String>>

# a status and a name, as one text in which letters are alike: two that are the
# same are one header of one answer
def sent.key(status: U32, name: String) -> String:
  U32.show(status) ++ " " ++ String.to_lower(name)

# the reason of the first of these that doesn't hold of a declaration
def sent.wrong(
  is_one: Bool,
  named: Bool,
  new: Bool,
  +name: String
) -> Maybe<&2, String>:
  match is_one named new:
    case False{} _ _:
      Some{"a header is declared under a status that is none"}
    case True{} False{} _:
      Some{"a header's name is no token, or is thalia's: " ++ name}
    case True{} True{} False{}:
      Some{"a header is declared twice under one status: " ++ name}
    case True{} True{} True{}:
      None{}

# the rest, unless this one is wrong
def sent.next(
  wrong: Maybe<&2, String>,
  rest: Unit -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match wrong:
    case None{}:
      rest(Unit{})
    case Some{why}:
      Some{why}

# what is wrong with these declarations, beside what was seen
def missent.go(
  sends: List<&2, Sent()>,
  +seen: List<&2, String>
) -> Maybe<&2, String>:
  match sends:
    case Nil{}:
      None{}
    case Con{(+status, (+name, _)), more}:
      +key = sent.key(status, name)
      sent.next(sent.wrong(is_status(status), Headers.fine(name, ""),
          Bool.not(Shapes.has(key, seen)), name),
        _u => missent.go(more, key <> seen))

# what is wrong with the headers a route declares, if anything
def missent(sends: List<&2, Sent()>) -> Maybe<&2, String>:
  missent.go(sends, Nil{})
