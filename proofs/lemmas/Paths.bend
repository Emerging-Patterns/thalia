# Paths that differ in the names of their inputs at most.
import Base
import 0xc5e55043351cdf0f8efa120da1a9b207/src/facts/bools.bend as Bools
import 0xc5e55043351cdf0f8efa120da1a9b207/src/facts/text.bend as Text
import ../../laws/defs/Documents.bend as Defs
import ../../src/input.bend as I
import ../../src/document.bend as D
import ../../src/declared.bend as Declared
import 0xc5e55043351cdf0f8efa120da1a9b207/src/object.bend as Object
import 0xc5e55043351cdf0f8efa120da1a9b207/src/shape.bend as S

# the code's parts without names are the laws'
law bare_same:
  for +parts: List<&2, String>
  {D.bare(parts) == Defs.unnamed(parts) : List<&2, String>}

def bare_same(parts):
  match parts:
    case Nil{}:
      {==}
    case Con{+part, +more}:
      Equal.cong(List<&2, String>, List<&2, String>,
        xx => D.bare.part(part) <> xx, D.bare(more), Defs.unnamed(more),
        bare_same(more))

# so two paths are alike for the one when they are for the other
law alike_same:
  for +one: String
  for +two: String
  {D.alike(one, two) == Defs.alike(one, two) : Bool}

def alike_same(one, two):
  %bare_same(String.split(one, '/')) :
    {D.alike(one, two) == String.eq(String.join(_, "/"),
      String.join(Defs.unnamed(String.split(two, '/')), "/")) : Bool}
  %bare_same(String.split(two, '/')) :
    {D.alike(one, two) == String.eq(D.unnamed(one), String.join(_, "/"))
      : Bool}
  {==}

# either way round, one is picked
law either:
  for +hit: Bool
  for +this: Maybe<&2, String>
  for +one: Maybe<&2, String>
  for +two: Maybe<&2, String>
  for +same: {one == two : Maybe<&2, String>}
  {D.or_else(Maybe<&2, String>, hit, this, _u => one)
    == Bool.pick(Maybe<&2, String>, hit, this, two) : Maybe<&2, String>}

def either(hit, this, one, two, same):
  match hit:
    case True{}:
      {==}
    case False{}:
      same

# and the first of them is the same
law first_same:
  for +docs: List<&2, D.Doc>
  for +path: String
  {D.first_alike(docs, path) == Defs.first_alike(docs, path)
    : Maybe<&2, String>}

def first_same(docs, path):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, +more}:
      %alike_same(at, path) :
        {D.first_alike(D.Doc{of, at, id, says, inputs, status, answer, refused, sends} <> more,
          path) == Bool.pick(Maybe<&2, String>, _, Some{at},
            Defs.first_alike(more, path)) : Maybe<&2, String>}
      either(D.alike(at, path), Some{at}, D.first_alike(more, path),
        Defs.first_alike(more, path), first_same(more, path))

# a path is alike itself
law alike_own:
  for +path: String
  {D.alike(path, path) == True{} : Bool}

def alike_own(path):
  Text.text_same(D.unnamed(path))

# what is alike a path has the same first one
law first_of_alike:
  for +docs: List<&2, D.Doc>
  for +one: String
  for +two: String
  for +same: {D.unnamed(one) == D.unnamed(two) : String}
  {D.first_alike(docs, one) == D.first_alike(docs, two) : Maybe<&2, String>}

def first_of_alike(docs, one, two, same):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, +more}:
      %same :
        {D.or_else(Maybe<&2, String>, D.alike(at, one), Some{at},
          _u => D.first_alike(more, one))
          == D.or_else(Maybe<&2, String>, String.eq(D.unnamed(at), _), Some{at},
            _u => D.first_alike(more, two)) : Maybe<&2, String>}
      Equal.cong(Maybe<&2, String>, Maybe<&2, String>,
        xx => D.or_else(Maybe<&2, String>, D.alike(at, one), Some{at},
          _u => xx),
        D.first_alike(more, one), D.first_alike(more, two),
        first_of_alike(more, one, two, same))

# the first that is alike is alike, once it is known whether the one at hand is
law found_alike.at:
  for +hit: Bool
  for +at: String
  for +path: String
  for +rest: Maybe<&2, String>
  for +found: String
  for +here: {D.alike(at, path) == hit : Bool}
  for ih: @got: {rest == Some{found} : Maybe<&2, String>} ->
    {D.alike(found, path) == True{} : Bool}
  for +got: {D.or_else(Maybe<&2, String>, hit, Some{at}, _u => rest)
    == Some{found} : Maybe<&2, String>}
  {D.alike(found, path) == True{} : Bool}

def found_alike.at(hit, at, path, rest, found, here, ih, got):
  match hit:
    case True{}:
      %Equal.cong(Maybe<&2, String>, String,
        xx => Maybe.default(&2, String, xx, path), Some{at}, Some{found}, got) :
        {D.alike(_, path) == True{} : Bool}
      here
    case False{}:
      ih(got)

# the first that is alike is alike
law found_alike:
  for +docs: List<&2, D.Doc>
  for +path: String
  for +found: String
  for +got: {D.first_alike(docs, path) == Some{found} : Maybe<&2, String>}
  {D.alike(found, path) == True{} : Bool}

def found_alike(docs, path, found, got):
  match docs:
    case Nil{}:
      Empty.absurd({D.alike(found, path) == True{} : Bool},
        Bools.impossible(Equal.cong(Maybe<&2, String>, Bool,
          xx => Maybe.is_some(&2, String, xx), None{}, Some{found}, got)))
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, +more}:
      found_alike.at(D.alike(at, path), at, path, D.first_alike(more, path),
        found, {==}, ee => found_alike(more, path, found, ee), got)

# so it is the first that is alike itself
law first_first:
  for +docs: List<&2, D.Doc>
  for +path: String
  for +found: String
  for +got: {D.first_alike(docs, path) == Some{found} : Maybe<&2, String>}
  {D.first_alike(docs, found) == Some{found} : Maybe<&2, String>}

def first_first(docs, path, found, got):
  Equal.trans(Maybe<&2, String>, D.first_alike(docs, found),
    D.first_alike(docs, path), Some{found},
    first_of_alike(docs, found, path,
      Text.text_equal(D.unnamed(found), D.unnamed(path),
        found_alike(docs, path, found, got))),
    got)

# whether some route is told of under this path
def keyed(
  docs: List<&2, D.Doc>,
  +all: List<&2, D.Doc>,
  +path: String
) -> Bool:
  match docs:
    case Nil{}:
      False{}
    case Con{D.Doc{_, at, _, _, _, _, _, _, _}, more}:
      Bool.or(String.eq(D.told_as(all, at), path), keyed(more, all, path))

# whether every route's path has a first one that is alike
def found(docs: List<&2, D.Doc>, +all: List<&2, D.Doc>) -> Bool:
  match docs:
    case Nil{}:
      True{}
    case Con{D.Doc{_, at, _, _, _, _, _, _, _}, more}:
      Bool.and(Maybe.is_some(&2, String, D.first_alike(all, at)),
        found(more, all))

# with one more route there is still one
law some_more:
  for +hit: Bool
  for +at: String
  for +rest: Maybe<&2, String>
  for +had: {Maybe.is_some(&2, String, rest) == True{} : Bool}
  {Maybe.is_some(&2, String,
    D.or_else(Maybe<&2, String>, hit, Some{at}, _u => rest)) == True{} : Bool}

def some_more(hit, at, rest, had):
  match hit:
    case True{}:
      {==}
    case False{}:
      had

# and so for all of them
law found_more:
  for +docs: List<&2, D.Doc>
  for +doc: D.Doc
  for +all: List<&2, D.Doc>
  for +had: {found(docs, all) == True{} : Bool}
  {found(docs, doc <> all) == True{} : Bool}

def found_more(docs, doc, all, had):
  match docs doc:
    case Nil{} _:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, +more}
        D.Doc{+o2, +a2, +i2, +s2, +n2, +t2, +w2, +f2, +g2}:
      Bools.both(
        Maybe.is_some(&2, String,
          D.first_alike(D.Doc{o2, a2, i2, s2, n2, t2, w2, f2, g2} <> all, at)),
        found(more, D.Doc{o2, a2, i2, s2, n2, t2, w2, f2, g2} <> all),
        some_more(D.alike(a2, at), a2, D.first_alike(all, at),
          Bools.left(Maybe.is_some(&2, String, D.first_alike(all, at)),
            found(more, all), had)),
        found_more(more, D.Doc{o2, a2, i2, s2, n2, t2, w2, f2, g2}, all,
          Bools.right(Maybe.is_some(&2, String, D.first_alike(all, at)),
            found(more, all), had)))

# a route that is one of them is there for itself
law some_own:
  for +hit: Bool
  for +at: String
  for +rest: Maybe<&2, String>
  for +own: {hit == True{} : Bool}
  {Maybe.is_some(&2, String,
    D.or_else(Maybe<&2, String>, hit, Some{at}, _u => rest)) == True{} : Bool}

def some_own(hit, at, rest, own):
  match hit:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({Maybe.is_some(&2, String, rest) == True{} : Bool},
        Bools.impossible(own))

# every one of the routes has a first one
law found_all:
  for +docs: List<&2, D.Doc>
  {found(docs, docs) == True{} : Bool}

def found_all(docs):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, +more}:
      Bools.both(
        Maybe.is_some(&2, String,
          D.first_alike(D.Doc{of, at, id, says, inputs, status, answer, refused, sends} <> more,
            at)),
        found(more, D.Doc{of, at, id, says, inputs, status, answer, refused, sends} <> more),
        some_own(D.alike(at, at), at, D.first_alike(more, at), alike_own(at)),
        found_more(more, D.Doc{of, at, id, says, inputs, status, answer, refused, sends}, more,
          found_all(more)))

# the path a route is told of under is there, when it has a first one
law key_there:
  for +all: List<&2, D.Doc>
  for +at: String
  for +got: Maybe<&2, String>
  for +hit: {D.first_alike(all, at) == got : Maybe<&2, String>}
  for +had: {Maybe.is_some(&2, String, got) == True{} : Bool}
  {Defs.is_there(all, Maybe.default(&2, String, got, at)) == True{} : Bool}

def key_there(all, at, got, hit, had):
  match got:
    case None{}:
      Empty.absurd({Defs.is_there(all, at) == True{} : Bool},
        Bools.impossible(had))
    case Some{+key}:
      %first_same(all, key) :
        {Defs.is_text(_, key) == True{} : Bool}
      %Equal.sym(Maybe<&2, String>, D.first_alike(all, key), Some{key},
        first_first(all, at, key, hit)) :
        {Defs.is_text(_, key) == True{} : Bool}
      Text.text_same(key)

# a path some route is told of under is there, once it is known whether the one
# at hand is told of under it
law keyed_one:
  for +hit: Bool
  for +rest: Bool
  for +all: List<&2, D.Doc>
  for +at: String
  for +path: String
  for +here: {String.eq(D.told_as(all, at), path) == hit : Bool}
  for +had: {Maybe.is_some(&2, String, D.first_alike(all, at)) == True{} : Bool}
  for ih: @got: {rest == True{} : Bool} ->
    {Defs.is_there(all, path) == True{} : Bool}
  for +got: {Bool.or(hit, rest) == True{} : Bool}
  {Defs.is_there(all, path) == True{} : Bool}

def keyed_one(hit, rest, all, at, path, here, had, ih, got):
  match hit:
    case True{}:
      %Text.text_equal(D.told_as(all, at), path, here) :
        {Defs.is_there(all, _) == True{} : Bool}
      key_there(all, at, D.first_alike(all, at), {==}, had)
    case False{}:
      ih(got)

# a path some route is told of under is there
law keyed_is_there:
  for +docs: List<&2, D.Doc>
  for +all: List<&2, D.Doc>
  for +path: String
  for +had: {found(docs, all) == True{} : Bool}
  for +got: {keyed(docs, all, path) == True{} : Bool}
  {Defs.is_there(all, path) == True{} : Bool}

def keyed_is_there(docs, all, path, had, got):
  match docs:
    case Nil{}:
      Empty.absurd({Defs.is_there(all, path) == True{} : Bool},
        Bools.impossible(got))
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, +more}:
      keyed_one(String.eq(D.told_as(all, at), path), keyed(more, all, path),
        all, at, path, {==},
        Bools.left(Maybe.is_some(&2, String, D.first_alike(all, at)),
          found(more, all), had),
        ee => keyed_is_there(more, all, path,
          Bools.right(Maybe.is_some(&2, String, D.first_alike(all, at)),
            found(more, all), had), ee),
        got)

# a route's own path, when it is the first of those alike, is keyed, once it is
# known whether the one at hand is alike
law there_one:
  for +hit: Bool
  for +all: List<&2, D.Doc>
  for +at: String
  for +path: String
  for +rest: Maybe<&2, String>
  for +others: Bool
  for +own: {D.told_as(all, path) == path : String}
  for +here: {D.alike(at, path) == hit : Bool}
  for ih: @got: {rest == Some{path} : Maybe<&2, String>} ->
    {others == True{} : Bool}
  for +got: {D.or_else(Maybe<&2, String>, hit, Some{at}, _u => rest)
    == Some{path} : Maybe<&2, String>}
  {Bool.or(String.eq(D.told_as(all, at), path), others) == True{} : Bool}

def there_one(hit, all, at, path, rest, others, own, here, ih, got):
  match hit:
    case True{}:
      %Equal.sym(String, at, path, Equal.cong(Maybe<&2, String>, String,
        xx => Maybe.default(&2, String, xx, path), Some{at}, Some{path}, got)) :
        {Bool.or(String.eq(D.told_as(all, _), path), others) == True{} : Bool}
      %Equal.sym(String, D.told_as(all, path), path, own) :
        {Bool.or(String.eq(_, path), others) == True{} : Bool}
      %Equal.sym(Bool, String.eq(path, path), True{}, Text.text_same(path)) :
        {Bool.or(_, others) == True{} : Bool}
      {==}
    case False{}:
      Bools.or_right(String.eq(D.told_as(all, at), path), others, ih(got))

# a path that is there is one some route is told of under
law there_is_keyed:
  for +docs: List<&2, D.Doc>
  for +all: List<&2, D.Doc>
  for +path: String
  for +own: {D.told_as(all, path) == path : String}
  for +got: {D.first_alike(docs, path) == Some{path} : Maybe<&2, String>}
  {keyed(docs, all, path) == True{} : Bool}

def there_is_keyed(docs, all, path, own, got):
  match docs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool},
        Bools.impossible(Equal.cong(Maybe<&2, String>, Bool,
          xx => Maybe.is_some(&2, String, xx), None{}, Some{path}, got)))
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, +more}:
      there_one(D.alike(at, path), all, at, path, D.first_alike(more, path),
        keyed(more, all, path), own, {==},
        ee => there_is_keyed(more, all, path, own, ee), got)

# what is there is the first that is alike
law there_first:
  for +got: Maybe<&2, String>
  for +path: String
  for +there: {Defs.is_text(got, path) == True{} : Bool}
  {got == Some{path} : Maybe<&2, String>}

def there_first(got, path, there):
  match got:
    case None{}:
      Empty.absurd({None{} == Some{path} : Maybe<&2, String>},
        Bools.impossible(there))
    case Some{+key}:
      Equal.cong(String, Maybe<&2, String>, xx => Some{xx}, key, path,
        Text.text_equal(key, path, there))

# two truths that each follow from the other are one
law both_ways:
  for +one: Bool
  for +two: Bool
  for to: @got: {one == True{} : Bool} -> {two == True{} : Bool}
  for back: @got: {two == True{} : Bool} -> {one == True{} : Bool}
  {one == two : Bool}

def both_ways(one, two, to, back):
  match one two:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Equal.sym(Bool, False{}, True{}, to({==}))
    case False{} True{}:
      back({==})

# the first of those alike a path that is there is that path
law keyed_back:
  for +docs: List<&2, D.Doc>
  for +path: String
  for +got: {Defs.is_there(docs, path) == True{} : Bool}
  {keyed(docs, docs, path) == True{} : Bool}

def keyed_back(docs, path, got):
  +first = Equal.trans(Maybe<&2, String>, D.first_alike(docs, path),
    Defs.first_alike(docs, path), Some{path}, first_same(docs, path),
    there_first(Defs.first_alike(docs, path), path, got))
  there_is_keyed(docs, docs, path,
    Equal.cong(Maybe<&2, String>, String,
      xx => Maybe.default(&2, String, xx, path), D.first_alike(docs, path),
      Some{path}, first),
    first)

# the routes are told of under exactly the paths that are there
law keyed_there:
  for +docs: List<&2, D.Doc>
  for +path: String
  {keyed(docs, docs, path) == Defs.is_there(docs, path) : Bool}

def keyed_there(docs, path):
  both_ways(keyed(docs, docs, path), Defs.is_there(docs, path),
    got => keyed_is_there(docs, docs, path, found_all(docs), got),
    got => keyed_back(docs, path, got))

# a route's path is one of theirs
law path_found:
  for +docs: List<&2, D.Doc>
  for +path: String
  for +has: {Defs.has_path(docs, path) == True{} : Bool}
  {Maybe.is_some(&2, String, D.first_alike(docs, path)) == True{} : Bool}

# once it is known whether the one at hand has it
law path_found.at:
  for +hit: Bool
  for +at: String
  for +path: String
  for +more: List<&2, D.Doc>
  for +here: {String.eq(at, path) == hit : Bool}
  for +has: {Bool.or(hit, Defs.has_path(more, path)) == True{} : Bool}
  for ih: @got: {Defs.has_path(more, path) == True{} : Bool} ->
    {Maybe.is_some(&2, String, D.first_alike(more, path)) == True{} : Bool}
  {Maybe.is_some(&2, String, D.or_else(Maybe<&2, String>, D.alike(at, path),
    Some{at}, _u => D.first_alike(more, path))) == True{} : Bool}

def path_found.at(hit, at, path, more, here, has, ih):
  match hit:
    case True{}:
      %Equal.sym(String, at, path, Text.text_equal(at, path, here)) :
        {Maybe.is_some(&2, String, D.or_else(Maybe<&2, String>,
          D.alike(_, path), Some{_}, _u => D.first_alike(more, path)))
          == True{} : Bool}
      some_own(D.alike(path, path), path, D.first_alike(more, path),
        alike_own(path))
    case False{}:
      some_more(D.alike(at, path), at, D.first_alike(more, path), ih(has))

def path_found(docs, path, has):
  match docs:
    case Nil{}:
      Empty.absurd({Maybe.is_some(&2, String, None{}) == True{} : Bool},
        Bools.impossible(has))
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, +more}:
      path_found.at(String.eq(at, path), at, path, more, {==}, has,
        ee => path_found(more, path, ee))

# every route's path is told of under one that is there
law stands:
  for +docs: List<&2, D.Doc>
  for +path: String
  for +has: {Defs.has_path(docs, path) == True{} : Bool}
  {Defs.is_there(docs, D.told_as(docs, path)) == True{} : Bool}

def stands(docs, path, has):
  key_there(docs, path, D.first_alike(docs, path), {==},
    path_found(docs, path, has))

# and that one is alike, once it is known whether there is a first one
law told_alike.at:
  for +docs: List<&2, D.Doc>
  for +path: String
  for +got: Maybe<&2, String>
  for +hit: {D.first_alike(docs, path) == got : Maybe<&2, String>}
  {D.alike(Maybe.default(&2, String, got, path), path) == True{} : Bool}

def told_alike.at(docs, path, got, hit):
  match got:
    case None{}:
      alike_own(path)
    case Some{+key}:
      found_alike(docs, path, key, hit)

# the path a route is told of under is alike its own
law told_alike:
  for +docs: List<&2, D.Doc>
  for +path: String
  {Defs.alike(D.told_as(docs, path), path) == True{} : Bool}

def told_alike(docs, path):
  %alike_same(D.told_as(docs, path), path) :
    {_ == True{} : Bool}
  told_alike.at(docs, path, D.first_alike(docs, path), {==})

# under its own names an input keeps its name
law renamed_own:
  for +names: List<&2, String>
  for +name: String
  {D.renamed(names, names, name) == name : String}

# once it is known whether it is the one at hand
law renamed_own.at:
  for +hit: Bool
  for +one: String
  for +name: String
  for +rest: String
  for +here: {String.eq(one, name) == hit : Bool}
  for +ih: {rest == name : String}
  {D.or_else(String, hit, one, _u => rest) == name : String}

def renamed_own.at(hit, one, name, rest, here, ih):
  match hit:
    case True{}:
      Text.text_equal(one, name, here)
    case False{}:
      ih

def renamed_own(names, name):
  match names:
    case Nil{}:
      {==}
    case Con{+one, +more}:
      renamed_own.at(String.eq(one, name), one, name,
        D.renamed(more, more, name), {==}, renamed_own(more, name))

# an input renamed to the name it has, or not, is as it was
law field_own:
  for +place: I.Place
  for +names: List<&2, String>
  for +name: String
  {D.named_in(place, names, names, name) == name : String}

def field_own(place, names, name):
  match place:
    case I.Path{}:
      renamed_own(names, name)
    case I.Query{}:
      {==}
    case I.Header{}:
      {==}
    case I.Cookie{}:
      {==}
    case I.Body{}:
      {==}

# and so are all the inputs
law renaming_own:
  for +names: List<&2, String>
  for +inputs: List<&2, I.Input>
  {D.renaming(names, names, inputs) == inputs : List<&2, I.Input>}

def renaming_own(names, inputs):
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{+place, S.Field{+name, +says, +presence, +shape}}, +more}:
      %Equal.sym(String, D.named_in(place, names, names, name), name,
        field_own(place, names, name)) :
        {I.Input{place, S.Field{_, says, presence, shape}}
          <> D.renaming(names, names, more)
          == I.Input{place, S.Field{name, says, presence, shape}} <> more
          : List<&2, I.Input>}
      Equal.cong(List<&2, I.Input>, List<&2, I.Input>,
        xx => I.Input{place, S.Field{name, says, presence, shape}} <> xx,
        D.renaming(names, names, more), more, renaming_own(names, more))

# --- the paths as they are made, each path read once ---

# the first that is alike is found by the path without names
law keyed_first:
  for +docs: List<&2, D.Doc>
  for +path: String
  {D.keyed.first(D.keyed(docs), D.unnamed(path)) == D.first_alike(docs, path)
    : Maybe<&2, String>}

def keyed_first(docs, path):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, +more}:
      Equal.cong(Maybe<&2, String>, Maybe<&2, String>,
        xx => D.or_else(Maybe<&2, String>, D.alike(at, path), Some{at},
          _u => xx),
        D.keyed.first(D.keyed(more), D.unnamed(path)),
        D.first_alike(more, path), keyed_first(more, path))

# one operation more, when it is so
law keyed_one_more:
  for +hit: Bool
  for +path: String
  for +verb: String
  for +at: String
  for +id: String
  for +says: String
  for +inputs: List<&2, I.Input>
  for +status: U32
  for +answer: S.Shape
  for +refused: List<&2, Declared.Refusal()>
  for +sends: List<&2, Declared.Sent()>
  for +rest: List<&2, Object.Member()>
  for +other: List<&2, Object.Member()>
  for +same: {rest == other : List<&2, Object.Member()>}
  {D.keyed.one(hit, path, D.Doc{verb, at, id, says, inputs, status, answer, refused, sends},
      rest)
    == I.with(Object.Member(), hit, (String.to_lower(verb),
      D.operation(D.under(path,
        D.Doc{verb, at, id, says, inputs, status, answer, refused, sends}))), other)
    : List<&2, Object.Member()>}

def keyed_one_more(
  hit,
  path,
  verb,
  at,
  id,
  says,
  inputs,
  status,
  answer,
  refused,
  sends,
  rest,
  other,
  same
):
  match hit:
    case True{}:
      Equal.cong(List<&2, Object.Member()>, List<&2, Object.Member()>,
        xx => (String.to_lower(verb), D.operation(D.under(path,
          D.Doc{verb, at, id, says, inputs, status, answer, refused, sends}))) <> xx,
        rest, other, same)
    case False{}:
      same

# the operations of a path
law keyed_in:
  for +docs: List<&2, D.Doc>
  for +path: String
  {D.keyed.in(D.keyed(docs), D.unnamed(path), path) == D.in.path(docs, path)
    : List<&2, Object.Member()>}

def keyed_in(docs, path):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, +more}:
      keyed_one_more(D.alike(at, path), path, of, at, id, says, inputs, status,
        answer, refused, sends, D.keyed.in(D.keyed(more), D.unnamed(path), path),
        D.in.path(more, path), keyed_in(more, path))

# a path with its operations, as it is written
def entry(all: List<&2, D.Doc>, +key: String) -> Object.Member():
  (key, Object.object(D.in.path(all, key)))

# the same, read once
def entry.keyed(all: List<&2, D.Doc>, +key: String) -> Object.Member():
  (key, Object.object(D.keyed.in(D.keyed(all), D.unnamed(key), key)))

# which are one
law entry_same:
  for +all: List<&2, D.Doc>
  for +key: String
  {entry.keyed(all, key) == entry(all, key) : Object.Member()}

def entry_same(all, key):
  Equal.cong(List<&2, Object.Member()>, Object.Member(),
    xx => (key, Object.object(xx)),
    D.keyed.in(D.keyed(all), D.unnamed(key), key), D.in.path(all, key),
    keyed_in(all, key))

# and every path with them
law keyed_paths:
  for +docs: List<&2, D.Doc>
  for +all: List<&2, D.Doc>
  {D.keyed.paths(D.keyed(docs), D.keyed(all)) == D.paths(docs, all)
    : List<&2, Object.Member()>}

def keyed_paths(docs, all):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends}, +more}:
      %keyed_first(all, at) :
        {D.keyed.paths(D.keyed(D.Doc{of, at, id, says, inputs, status, answer, refused, sends}
            <> more), D.keyed(all))
          == entry(all, Maybe.default(&2, String, _, at))
            <> D.paths(more, all)
          : List<&2, Object.Member()>}
      %entry_same(all, Maybe.default(&2, String,
          D.keyed.first(D.keyed(all), D.unnamed(at)), at)) :
        {D.keyed.paths(D.keyed(D.Doc{of, at, id, says, inputs, status, answer, refused, sends}
            <> more), D.keyed(all))
          == _ <> D.paths(more, all) : List<&2, Object.Member()>}
      %keyed_paths(more, all) :
        {D.keyed.paths(D.keyed(D.Doc{of, at, id, says, inputs, status, answer, refused, sends}
            <> more), D.keyed(all))
          == entry.keyed(all, Maybe.default(&2, String,
              D.keyed.first(D.keyed(all), D.unnamed(at)), at)) <> _
          : List<&2, Object.Member()>}
      {==}
