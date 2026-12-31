# Paths that differ in the names of their inputs at most.
import Base
import 0xb8685a1199becb25163d4313eaae360a/src/facts/bools.bend as Bools
import 0xb8685a1199becb25163d4313eaae360a/src/facts/text.bend as Text
import ../../laws/defs/Documents.bend as Defs
import ../../src/input.bend as I
import ../../src/document.bend as D
import ../../src/declared.bend as Declared
import 0xb8685a1199becb25163d4313eaae360a/src/declared.bend as Shapes
import ezjson@1.15.0.0/src/value.bend as Value
import 0xb8685a1199becb25163d4313eaae360a/src/facts/digits.bend as Digits
import 0xb8685a1199becb25163d4313eaae360a/src/object.bend as Object
import 0xb8685a1199becb25163d4313eaae360a/src/shape.bend as S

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
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      %alike_same(at, path) :
        {D.first_alike(D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag} <> more,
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
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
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
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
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
    case Con{D.Doc{_, at, _, _, _, _, _, _, _, _}, more}:
      Bool.or(String.eq(D.told_as(all, at), path), keyed(more, all, path))

# whether every route's path has a first one that is alike
def found(docs: List<&2, D.Doc>, +all: List<&2, D.Doc>) -> Bool:
  match docs:
    case Nil{}:
      True{}
    case Con{D.Doc{_, at, _, _, _, _, _, _, _, _}, more}:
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
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}
        D.Doc{+o2, +a2, +i2, +s2, +n2, +t2, +w2, +f2, +g2, +tg2}:
      Bools.both(
        Maybe.is_some(&2, String,
          D.first_alike(D.Doc{o2, a2, i2, s2, n2, t2, w2, f2, g2, tg2} <> all, at)),
        found(more, D.Doc{o2, a2, i2, s2, n2, t2, w2, f2, g2, tg2} <> all),
        some_more(D.alike(a2, at), a2, D.first_alike(all, at),
          Bools.left(Maybe.is_some(&2, String, D.first_alike(all, at)),
            found(more, all), had)),
        found_more(more, D.Doc{o2, a2, i2, s2, n2, t2, w2, f2, g2, tg2}, all,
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
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      Bools.both(
        Maybe.is_some(&2, String,
          D.first_alike(D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag} <> more,
            at)),
        found(more, D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag} <> more),
        some_own(D.alike(at, at), at, D.first_alike(more, at), alike_own(at)),
        found_more(more, D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}, more,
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
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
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
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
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
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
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

# the name a route is told of under is alike its own
law alike_told:
  for +all: List<&2, D.Doc>
  for +at: String
  {D.alike(D.told_as(all, at), at) == True{} : Bool}

def alike_told(all, at):
  told_alike.at(all, at, D.first_alike(all, at), {==})

# --- the paths as they are made, reading little of the routes passed by ---

# a hash is itself
law number_same:
  for +aa: U32
  {U32.is_eq(aa, aa) == True{} : Bool}

# by the cases of aa
def number_same(aa):
  match aa:
    case U32{+ww}:
      Equal.cong(Cmp, Bool, xx => Cmp.is_eq(xx), Word.cmp(32n, ww, ww), EQ{},
        Text.word_same(32n, ww))

# texts that differ are not the same, whatever their hashes are
law same_no:
  for +hit: Bool
  for +one: String
  for +two: String
  for +differ: {String.eq(one, two) == False{} : Bool}
  {D.same(hit, one, two) == False{} : Bool}

def same_no(hit, one, two, differ):
  match hit:
    case True{}:
      differ
    case False{}:
      {==}

# a text and itself are, its hash compared first
law same_own:
  for +one: String
  {D.same(U32.is_eq(D.hash(one, 0), D.hash(one, 0)), one, one) == True{}
    : Bool}

def same_own(one):
  %Equal.sym(Bool, U32.is_eq(D.hash(one, 0), D.hash(one, 0)), True{},
    number_same(D.hash(one, 0))) : {D.same(_, one, one) == True{} : Bool}
  Text.text_same(one)

# once it is named whether the two are one
law same_eq.at:
  for +eq: Bool
  for +one: String
  for +two: String
  for +here: {String.eq(one, two) == eq : Bool}
  {D.same(U32.is_eq(D.hash(one, 0), D.hash(two, 0)), one, two) == eq : Bool}

def same_eq.at(eq, one, two, here):
  match eq:
    case False{}:
      same_no(U32.is_eq(D.hash(one, 0), D.hash(two, 0)), one, two, here)
    case True{}:
      %Text.text_equal(one, two, here) :
        {D.same(U32.is_eq(D.hash(one, 0), D.hash(_, 0)), one, _) == True{}
          : Bool}
      same_own(one)

# hashes first or not, texts are the same when they are
law same_eq:
  for +one: String
  for +two: String
  {D.same(U32.is_eq(D.hash(one, 0), D.hash(two, 0)), one, two)
    == String.eq(one, two) : Bool}

def same_eq(one, two):
  same_eq.at(String.eq(one, two), one, two, {==})

# the spot of the first route of this path without names, the first of these at
# this place
def spot(docs: List<&2, D.Doc>, +place: Nat, +bare: String) -> Maybe<&2, D.Spot>:
  match docs:
    case Nil{}:
      None{}
    case Con{D.Doc{_, +at, _, _, _, _, _, _, _, _}, more}:
      Bool.pick(Maybe<&2, D.Spot>, String.eq(D.unnamed(at), bare),
        Some{D.Spot{place, at}}, spot(more, 1n+place, bare))

# once it is known whether the route at hand is it
law spot.at:
  for +hit: Bool
  for +place: Nat
  for +at: String
  for +held: List<&2, D.Doc>
  for +rest: Maybe<&2, D.Spot>
  for +other: Maybe<&2, D.Spot>
  for +same: {rest == other : Maybe<&2, D.Spot>}
  for +named: {D.path_in(held) == at : String}
  {D.keyed.spot(hit, place, held, _u => rest)
    == Bool.pick(Maybe<&2, D.Spot>, hit, Some{D.Spot{place, at}}, other)
    : Maybe<&2, D.Spot>}

def spot.at(hit, place, at, held, rest, other, same, named):
  match hit:
    case True{}:
      Equal.cong(String, Maybe<&2, D.Spot>, xx => Some{D.Spot{place, xx}},
        D.path_in(held), at, named)
    case False{}:
      same

# the code finds that spot
law first_spot:
  for +docs: List<&2, D.Doc>
  for +place: Nat
  for +bare: String
  {D.keyed.first(D.keyed(docs, place), D.hash(bare, 0), bare)
    == spot(docs, place, bare) : Maybe<&2, D.Spot>}

def first_spot(docs, place, bare):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      %same_eq(D.unnamed(at), bare) :
        {D.keyed.first(D.keyed(D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
            <> more, place), D.hash(bare, 0), bare)
          == Bool.pick(Maybe<&2, D.Spot>, _, Some{D.Spot{place, at}},
            spot(more, 1n+place, bare)) : Maybe<&2, D.Spot>}
      spot.at(D.same(U32.is_eq(D.hash(D.unnamed(at), 0), D.hash(bare, 0)),
          D.unnamed(at), bare), place, at,
        [D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}],
        D.keyed.first(D.keyed(more, 1n+place), D.hash(bare, 0), bare),
        spot(more, 1n+place, bare), first_spot(more, 1n+place, bare), {==})

# one operation more, when it is so
law one_more:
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
  for +tag: String
  for +rest: List<&2, Object.Member()>
  for +other: List<&2, Object.Member()>
  for +same: {rest == other : List<&2, Object.Member()>}
  {D.keyed.one(hit, path, [D.Doc{verb, at, id, says, inputs, status, answer, refused, sends, tag}],
      rest)
    == I.with(Object.Member(), hit, (String.to_lower(verb),
      D.operation(D.under(path,
        D.Doc{verb, at, id, says, inputs, status, answer, refused, sends, tag}))), other)
    : List<&2, Object.Member()>}

def one_more(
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
  tag,
  rest,
  other,
  same
):
  match hit:
    case True{}:
      Equal.cong(List<&2, Object.Member()>, List<&2, Object.Member()>,
        xx => (String.to_lower(verb), D.operation(D.under(path,
          D.Doc{verb, at, id, says, inputs, status, answer, refused, sends, tag}))) <> xx,
        rest, other, same)
    case False{}:
      same

# the operations of a path
law in_path:
  for +docs: List<&2, D.Doc>
  for +place: Nat
  for +path: String
  {D.keyed.in(D.keyed(docs, place), D.hash(D.unnamed(path), 0),
      D.unnamed(path), path)
    == D.in.path(docs, path) : List<&2, Object.Member()>}

def in_path(docs, place, path):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      %same_eq(D.unnamed(at), D.unnamed(path)) :
        {D.keyed.in(D.keyed(D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
            <> more, place), D.hash(D.unnamed(path), 0), D.unnamed(path), path)
          == I.with(Object.Member(), _, (String.to_lower(of),
            D.operation(D.under(path,
              D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}))),
            D.in.path(more, path)) : List<&2, Object.Member()>}
      one_more(D.same(U32.is_eq(D.hash(D.unnamed(at), 0),
          D.hash(D.unnamed(path), 0)), D.unnamed(at), D.unnamed(path)),
        path, of, at, id, says, inputs, status, answer, refused, sends, tag,
        D.keyed.in(D.keyed(more, 1n+place), D.hash(D.unnamed(path), 0),
          D.unnamed(path), path),
        D.in.path(more, path), in_path(more, 1n+place, path))

# --- the tree loses no route that is looked for ---

# a bit is on its own side
law own_side:
  for +bb: Bool
  {Bool.not(Bool.xor(bb, bb)) == True{} : Bool}

def own_side(bb):
  match bb:
    case True{}:
      {==}
    case False{}:
      {==}

# once it is named whether the hashes are one
law parted.at:
  for +eq: Bool
  for +was: U32
  for +mark: U32
  for +bit: U32
  for +here: {U32.is_eq(was, mark) == eq : Bool}
  for +out: {Bool.not(Bool.xor(D.has_bit(was, bit), D.has_bit(mark, bit)))
    == False{} : Bool}
  {eq == False{} : Bool}

def parted.at(eq, was, mark, bit, here, out):
  match eq:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{},
        Bool.not(Bool.xor(D.has_bit(was, bit), D.has_bit(mark, bit))), False{},
        Equal.sym(Bool,
          Bool.not(Bool.xor(D.has_bit(was, bit), D.has_bit(mark, bit))),
          True{},
          %Equal.sym(U32, was, mark, Text.number_equal(was, mark, here)) :
            {Bool.not(Bool.xor(D.has_bit(_, bit), D.has_bit(mark, bit)))
              == True{} : Bool}
          own_side(D.has_bit(mark, bit))), out)

# a route on the other side of a bit hasn't the hash that is looked for
law parted:
  for +was: U32
  for +mark: U32
  for +bit: U32
  for +out: {Bool.not(Bool.xor(D.has_bit(was, bit), D.has_bit(mark, bit)))
    == False{} : Bool}
  {U32.is_eq(was, mark) == False{} : Bool}

def parted(was, mark, bit, out):
  parted.at(U32.is_eq(was, mark), was, mark, bit, {==}, out)

# once it is named whether the route at hand stays
law part_first.at:
  for +keep: Bool
  for +was: U32
  for +name: String
  for +place: Nat
  for +held: List<&2, D.Doc>
  for +near: List<&2, D.Keyed>
  for +more: List<&2, D.Keyed>
  for +mark: U32
  for +bare: String
  for +bit: U32
  for +here: {Bool.not(Bool.xor(D.has_bit(was, bit), D.has_bit(mark, bit)))
    == keep : Bool}
  for +ih: {D.keyed.first(near, mark, bare) == D.keyed.first(more, mark, bare)
    : Maybe<&2, D.Spot>}
  {D.keyed.first(D.part.one(keep, D.Keyed{was, name, place, held}, near),
      mark, bare)
    == D.keyed.first(D.Keyed{was, name, place, held} <> more, mark, bare)
    : Maybe<&2, D.Spot>}

def part_first.at(keep, was, name, place, held, near, more, mark, bare, bit, here, ih):
  match keep:
    case True{}:
      Equal.cong(Maybe<&2, D.Spot>, Maybe<&2, D.Spot>,
        xx => D.keyed.spot(D.same(U32.is_eq(was, mark), name, bare), place,
          held, _u => xx),
        D.keyed.first(near, mark, bare), D.keyed.first(more, mark, bare), ih)
    case False{}:
      %Equal.sym(Bool, U32.is_eq(was, mark), False{},
        parted(was, mark, bit, here)) :
        {D.keyed.first(near, mark, bare)
          == D.keyed.spot(D.same(_, name, bare), place, held,
            _u => D.keyed.first(more, mark, bare)) : Maybe<&2, D.Spot>}
      ih

# the first of a hash is found on its side
law part_first:
  for +routes: List<&2, D.Keyed>
  for +mark: U32
  for +bare: String
  for +bit: U32
  {D.keyed.first(D.part(routes, bit, D.has_bit(mark, bit)), mark, bare)
    == D.keyed.first(routes, mark, bare) : Maybe<&2, D.Spot>}

def part_first(routes, mark, bare, bit):
  match routes:
    case Nil{}:
      {==}
    case Con{D.Keyed{+was, +name, +place, +held}, +more}:
      part_first.at(
        Bool.not(Bool.xor(D.has_bit(was, bit), D.has_bit(mark, bit))), was,
        name, place, held, D.part(more, bit, D.has_bit(mark, bit)), more, mark,
        bare, bit, {==}, part_first(more, mark, bare, bit))

# and once it is named whether it stays, for the operations
law part_in.at:
  for +keep: Bool
  for +was: U32
  for +name: String
  for +place: Nat
  for +held: List<&2, D.Doc>
  for +near: List<&2, D.Keyed>
  for +more: List<&2, D.Keyed>
  for +mark: U32
  for +bare: String
  for +path: String
  for +bit: U32
  for +here: {Bool.not(Bool.xor(D.has_bit(was, bit), D.has_bit(mark, bit)))
    == keep : Bool}
  for +ih: {D.keyed.in(near, mark, bare, path)
    == D.keyed.in(more, mark, bare, path) : List<&2, Object.Member()>}
  {D.keyed.in(D.part.one(keep, D.Keyed{was, name, place, held}, near), mark,
      bare, path)
    == D.keyed.in(D.Keyed{was, name, place, held} <> more, mark, bare, path)
    : List<&2, Object.Member()>}

def part_in.at(keep, was, name, place, held, near, more, mark, bare, path, bit, here, ih):
  match keep:
    case True{}:
      Equal.cong(List<&2, Object.Member()>, List<&2, Object.Member()>,
        xx => D.keyed.one(D.same(U32.is_eq(was, mark), name, bare), path, held,
          xx),
        D.keyed.in(near, mark, bare, path), D.keyed.in(more, mark, bare, path),
        ih)
    case False{}:
      %Equal.sym(Bool, U32.is_eq(was, mark), False{},
        parted(was, mark, bit, here)) :
        {D.keyed.in(near, mark, bare, path)
          == D.keyed.one(D.same(_, name, bare), path, held,
            D.keyed.in(more, mark, bare, path)) : List<&2, Object.Member()>}
      ih

# the operations of a hash are all on its side
law part_in:
  for +routes: List<&2, D.Keyed>
  for +mark: U32
  for +bare: String
  for +path: String
  for +bit: U32
  {D.keyed.in(D.part(routes, bit, D.has_bit(mark, bit)), mark, bare, path)
    == D.keyed.in(routes, mark, bare, path) : List<&2, Object.Member()>}

def part_in(routes, mark, bare, path, bit):
  match routes:
    case Nil{}:
      {==}
    case Con{D.Keyed{+was, +name, +place, +held}, +more}:
      part_in.at(
        Bool.not(Bool.xor(D.has_bit(was, bit), D.has_bit(mark, bit))), was,
        name, place, held, D.part(more, bit, D.has_bit(mark, bit)), more, mark,
        bare, path, bit, {==}, part_in(more, mark, bare, path, bit))

# the routes on the side of a hash, halved this many times
def narrow(
  depth: Nat,
  +bit: U32,
  routes: List<&2, D.Keyed>,
  +mark: U32
) -> List<&2, D.Keyed>:
  match depth:
    case 0n:
      routes
    case 1n+less:
      narrow(less, U32.mul(bit, 2), D.part(routes, bit, D.has_bit(mark, bit)),
        mark)

# the side taken is the tree of that side's routes
law side_grown:
  for +high: Bool
  for +less: Nat
  for +bit: U32
  for +next: U32
  for +routes: List<&2, D.Keyed>
  {D.side(high, D.grow(less, next, D.part(routes, bit, False{})),
      D.grow(less, next, D.part(routes, bit, True{})))
    == D.grow(less, next, D.part(routes, bit, high)) : D.Tree}

def side_grown(high, less, bit, next, routes):
  match high:
    case True{}:
      {==}
    case False{}:
      {==}

# the leaf of a hash holds those
law leaf_narrow:
  for +depth: Nat
  for +bit: U32
  for +routes: List<&2, D.Keyed>
  for +mark: U32
  {D.leaf(depth, D.grow(depth, bit, routes), bit, mark)
    == narrow(depth, bit, routes, mark) : List<&2, D.Keyed>}

def leaf_narrow(depth, bit, routes, mark):
  match depth:
    case 0n:
      {==}
    case 1n+(+less):
      %Equal.sym(D.Tree,
        D.side(D.has_bit(mark, bit),
          D.grow(less, U32.mul(bit, 2), D.part(routes, bit, False{})),
          D.grow(less, U32.mul(bit, 2), D.part(routes, bit, True{}))),
        D.grow(less, U32.mul(bit, 2),
          D.part(routes, bit, D.has_bit(mark, bit))),
        side_grown(D.has_bit(mark, bit), less, bit, U32.mul(bit, 2), routes)) :
        {D.leaf(less, _, U32.mul(bit, 2), mark)
          == narrow(less, U32.mul(bit, 2),
            D.part(routes, bit, D.has_bit(mark, bit)), mark)
          : List<&2, D.Keyed>}
      leaf_narrow(less, U32.mul(bit, 2),
        D.part(routes, bit, D.has_bit(mark, bit)), mark)

# so the first is found there
law narrow_first:
  for +depth: Nat
  for +bit: U32
  for +routes: List<&2, D.Keyed>
  for +mark: U32
  for +bare: String
  {D.keyed.first(narrow(depth, bit, routes, mark), mark, bare)
    == D.keyed.first(routes, mark, bare) : Maybe<&2, D.Spot>}

def narrow_first(depth, bit, routes, mark, bare):
  match depth:
    case 0n:
      {==}
    case 1n+(+less):
      Equal.trans(Maybe<&2, D.Spot>,
        D.keyed.first(narrow(less, U32.mul(bit, 2),
          D.part(routes, bit, D.has_bit(mark, bit)), mark), mark, bare),
        D.keyed.first(D.part(routes, bit, D.has_bit(mark, bit)), mark, bare),
        D.keyed.first(routes, mark, bare),
        narrow_first(less, U32.mul(bit, 2),
          D.part(routes, bit, D.has_bit(mark, bit)), mark, bare),
        part_first(routes, mark, bare, bit))

# and all the operations
law narrow_in:
  for +depth: Nat
  for +bit: U32
  for +routes: List<&2, D.Keyed>
  for +mark: U32
  for +bare: String
  for +path: String
  {D.keyed.in(narrow(depth, bit, routes, mark), mark, bare, path)
    == D.keyed.in(routes, mark, bare, path) : List<&2, Object.Member()>}

def narrow_in(depth, bit, routes, mark, bare, path):
  match depth:
    case 0n:
      {==}
    case 1n+(+less):
      Equal.trans(List<&2, Object.Member()>,
        D.keyed.in(narrow(less, U32.mul(bit, 2),
          D.part(routes, bit, D.has_bit(mark, bit)), mark), mark, bare, path),
        D.keyed.in(D.part(routes, bit, D.has_bit(mark, bit)), mark, bare, path),
        D.keyed.in(routes, mark, bare, path),
        narrow_in(less, U32.mul(bit, 2),
          D.part(routes, bit, D.has_bit(mark, bit)), mark, bare, path),
        part_in(routes, mark, bare, path, bit))

# --- each path once ---

# a path with its operations, as it is written
def entry(all: List<&2, D.Doc>, +key: String) -> Object.Member():
  (key, Object.object(D.in.path(all, key)))

# these before those, the last first
def onto(gone: List<&2, D.Doc>, rest: List<&2, D.Doc>) -> List<&2, D.Doc>:
  match gone:
    case Nil{}:
      rest
    case Con{doc, more}:
      onto(more, doc <> rest)

# one spot, else the other
def either_spot(
  one: Maybe<&2, D.Spot>,
  other: Maybe<&2, D.Spot>
) -> Maybe<&2, D.Spot>:
  match one:
    case Some{spot}:
      Some{spot}
    case None{}:
      other

# the spot of the first of this path among routes that have been gone through,
# the last first
def early(gone: List<&2, D.Doc>, +bare: String) -> Maybe<&2, D.Spot>:
  match gone:
    case Nil{}:
      None{}
    case Con{D.Doc{_, +at, _, _, _, _, _, _, _, _}, +more}:
      either_spot(early(more, bare),
        Bool.pick(Maybe<&2, D.Spot>, String.eq(D.unnamed(at), bare),
          Some{D.Spot{List.length(&2, D.Doc, more), at}}, None{}))

# choosing one spot or another, either way round
law either_pick:
  for +one: Maybe<&2, D.Spot>
  for +hit: Bool
  for +here: D.Spot
  for +other: Maybe<&2, D.Spot>
  {either_spot(one, Bool.pick(Maybe<&2, D.Spot>, hit, Some{here}, other))
    == either_spot(either_spot(one,
      Bool.pick(Maybe<&2, D.Spot>, hit, Some{here}, None{})), other)
    : Maybe<&2, D.Spot>}

def either_pick(one, hit, here, other):
  match one hit:
    case Some{_} _:
      {==}
    case None{} True{}:
      {==}
    case None{} False{}:
      {==}

# so the first of all of them is one gone through, else one still to come
law spot_split:
  for +gone: List<&2, D.Doc>
  for +rest: List<&2, D.Doc>
  for +bare: String
  {spot(onto(gone, rest), 0n, bare)
    == either_spot(early(gone, bare),
      spot(rest, List.length(&2, D.Doc, gone), bare)) : Maybe<&2, D.Spot>}

def spot_split(gone, rest, bare):
  match gone:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      Equal.trans(Maybe<&2, D.Spot>, spot(onto(more,
        D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
          <> rest), 0n, bare),
        either_spot(early(more, bare),
          spot(
            D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
              <> rest, List.length(&2, D.Doc, more), bare)),
        either_spot(early(D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag} <> more, bare),
          spot(rest, List.length(&2, D.Doc,
            D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
              <> more), bare)),
        spot_split(more, D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag} <> rest, bare),
        either_pick(early(more, bare), String.eq(D.unnamed(at), bare),
          D.Spot{List.length(&2, D.Doc, more), at},
          spot(rest, 1n+List.length(&2, D.Doc, more), bare)))

# a number is below the next one
law below_next:
  for +nn: Nat
  {Nat.is_lt(nn, 1n+nn) == True{} : Bool}

def below_next(nn):
  match nn:
    case 0n:
      {==}
    case 1n+pp:
      below_next(pp)

# what is below a number is below the next one
law below_more:
  for +aa: Nat
  for +bb: Nat
  for +lt: {Nat.is_lt(aa, bb) == True{} : Bool}
  {Nat.is_lt(aa, 1n+bb) == True{} : Bool}

def below_more(aa, bb, lt):
  match aa bb:
    case 0n _:
      {==}
    case 1n+pp 0n:
      Empty.absurd({Nat.is_lt(1n+pp, 1n) == True{} : Bool},
        Bools.impossible(lt))
    case 1n+pp 1n+qq:
      below_more(pp, qq, lt)

# and is not that number
law below_other:
  for +aa: Nat
  for +bb: Nat
  for +lt: {Nat.is_lt(aa, bb) == True{} : Bool}
  {Nat.is_eq(aa, bb) == False{} : Bool}

def below_other(aa, bb, lt):
  match aa bb:
    case 0n 0n:
      Empty.absurd({Nat.is_eq(0n, 0n) == False{} : Bool},
        Bools.impossible(lt))
    case 0n 1n+qq:
      {==}
    case 1n+pp 0n:
      {==}
    case 1n+pp 1n+qq:
      below_other(pp, qq, lt)

# whether a spot's place is below this one
def below(found: Maybe<&2, D.Spot>, +nn: Nat) -> Bool:
  match found:
    case Some{D.Spot{place, _}}:
      Nat.is_lt(place, nn)
    case None{}:
      True{}

# one place more is still above
law below_either:
  for +one: Maybe<&2, D.Spot>
  for +hit: Bool
  for +at: String
  for +nn: Nat
  for +was: {below(one, nn) == True{} : Bool}
  {below(either_spot(one, Bool.pick(Maybe<&2, D.Spot>, hit,
    Some{D.Spot{nn, at}}, None{})), 1n+nn) == True{} : Bool}

def below_either(one, hit, at, nn, was):
  match one hit:
    case Some{D.Spot{place, _}} _:
      below_more(place, nn, was)
    case None{} True{}:
      below_next(nn)
    case None{} False{}:
      {==}

# a route gone through is at a place below those to come
law early_below:
  for +gone: List<&2, D.Doc>
  for +bare: String
  {below(early(gone, bare), List.length(&2, D.Doc, gone)) == True{} : Bool}

def early_below(gone, bare):
  match gone:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      below_either(early(more, bare), String.eq(D.unnamed(at), bare), at,
        List.length(&2, D.Doc, more), early_below(more, bare))

# the path of a spot
def path_of(found: Maybe<&2, D.Spot>) -> Maybe<&2, String>:
  match found:
    case Some{D.Spot{_, path}}:
      Some{path}
    case None{}:
      None{}

# once it is known whether the one at hand is it
law spot_path.at:
  for +hit: Bool
  for +place: Nat
  for +at: String
  for +rest: Maybe<&2, D.Spot>
  for +other: Maybe<&2, String>
  for +same: {path_of(rest) == other : Maybe<&2, String>}
  {path_of(Bool.pick(Maybe<&2, D.Spot>, hit, Some{D.Spot{place, at}}, rest))
    == D.or_else(Maybe<&2, String>, hit, Some{at}, _u => other)
    : Maybe<&2, String>}

def spot_path.at(hit, place, at, rest, other, same):
  match hit:
    case True{}:
      {==}
    case False{}:
      same

# the path of the first spot is the first alike
law spot_path:
  for +docs: List<&2, D.Doc>
  for +place: Nat
  for +path: String
  {path_of(spot(docs, place, D.unnamed(path))) == D.first_alike(docs, path)
    : Maybe<&2, String>}

def spot_path(docs, place, path):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      spot_path.at(D.alike(at, path), place, at,
        spot(more, 1n+place, D.unnamed(path)), D.first_alike(more, path),
        spot_path(more, 1n+place, path))

# the names that routes gone through are told of under, the last first
def had(gone: List<&2, D.Doc>, +all: List<&2, D.Doc>) -> List<&2, String>:
  match gone:
    case Nil{}:
      Nil{}
    case Con{D.Doc{_, at, _, _, _, _, _, _, _, _}, more}:
      D.told_as(all, at) <> had(more, all)

# the name an alike route is told of under is this route's
law same_name:
  for +all: List<&2, D.Doc>
  for +at: String
  for +path: String
  for +key: String
  for +alike: {String.eq(D.unnamed(at), D.unnamed(path)) == True{} : Bool}
  for +first: {D.first_alike(all, path) == Some{key} : Maybe<&2, String>}
  {String.eq(key, D.told_as(all, at)) == True{} : Bool}

def same_name(all, at, path, key, alike, first):
  %Equal.sym(Maybe<&2, String>, D.first_alike(all, at), Some{key},
    Equal.trans(Maybe<&2, String>, D.first_alike(all, at),
      D.first_alike(all, path), Some{key},
      first_of_alike(all, at, path,
        Text.text_equal(D.unnamed(at), D.unnamed(path), alike)), first)) :
    {String.eq(key, Maybe.default(&2, String, _, at)) == True{} : Bool}
  Text.text_same(key)

# once it is named whether the route at hand is alike
law has_name.at:
  for +hit: Bool
  for +found: Maybe<&2, D.Spot>
  for +all: List<&2, D.Doc>
  for +at: String
  for +path: String
  for +key: String
  for +more: List<&2, String>
  for +count: Nat
  for +here: {String.eq(D.unnamed(at), D.unnamed(path)) == hit : Bool}
  for +first: {D.first_alike(all, path) == Some{key} : Maybe<&2, String>}
  for +some: {Maybe.is_some(&2, D.Spot, either_spot(found,
    Bool.pick(Maybe<&2, D.Spot>, hit, Some{D.Spot{count, at}}, None{})))
    == True{} : Bool}
  for ih: @got: {Maybe.is_some(&2, D.Spot, found) == True{} : Bool} ->
    {Shapes.has(key, more) == True{} : Bool}
  {Bool.or(String.eq(key, D.told_as(all, at)), Shapes.has(key, more))
    == True{} : Bool}

def has_name.at(hit, found, all, at, path, key, more, count, here, first, some, ih):
  match hit found:
    case True{} _:
      %Equal.sym(Bool, String.eq(key, D.told_as(all, at)), True{},
        same_name(all, at, path, key, here, first)) :
        {Bool.or(_, Shapes.has(key, more)) == True{} : Bool}
      {==}
    case False{} Some{_}:
      %Equal.sym(Bool, Shapes.has(key, more), True{}, ih({==})) :
        {Bool.or(String.eq(key, D.told_as(all, at)), _) == True{} : Bool}
      Bools.or_right(String.eq(key, D.told_as(all, at)), True{}, {==})
    case False{} None{}:
      Empty.absurd({Bool.or(String.eq(key, D.told_as(all, at)),
        Shapes.has(key, more)) == True{} : Bool}, Bools.impossible(some))

# a path whose first has been gone through has its name among those
law has_name:
  for +gone: List<&2, D.Doc>
  for +all: List<&2, D.Doc>
  for +path: String
  for +key: String
  for +first: {D.first_alike(all, path) == Some{key} : Maybe<&2, String>}
  for +some: {Maybe.is_some(&2, D.Spot, early(gone, D.unnamed(path)))
    == True{} : Bool}
  {Shapes.has(key, had(gone, all)) == True{} : Bool}

def has_name(gone, all, path, key, first, some):
  match gone:
    case Nil{}:
      Empty.absurd({Shapes.has(key, Nil{}) == True{} : Bool},
        Bools.impossible(some))
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      has_name.at(String.eq(D.unnamed(at), D.unnamed(path)),
        early(more, D.unnamed(path)), all, at, path, key, had(more, all),
        List.length(&2, D.Doc, more), {==}, first, some,
        got => has_name(more, all, path, key, first, got))

# the name of a route that is not alike is not this path, once it is named
# whether it is
law other_name:
  for +eq: Bool
  for +all: List<&2, D.Doc>
  for +at: String
  for +path: String
  for +here: {String.eq(path, D.told_as(all, at)) == eq : Bool}
  for +differ: {String.eq(D.unnamed(at), D.unnamed(path)) == False{} : Bool}
  {eq == False{} : Bool}

def other_name(eq, all, at, path, here, differ):
  match eq:
    case False{}:
      {==}
    case True{}:
      +named = D.told_as(all, at)
      Equal.trans(Bool, True{}, String.eq(D.unnamed(at), D.unnamed(path)),
        False{},
        Equal.sym(Bool, String.eq(D.unnamed(at), D.unnamed(path)), True{},
          %Equal.sym(String, path, named,
              Text.text_equal(path, named, here)) :
            {String.eq(D.unnamed(at), D.unnamed(_)) == True{} : Bool}
          %Equal.sym(String, D.unnamed(named), D.unnamed(at),
              Text.text_equal(D.unnamed(named), D.unnamed(at),
                alike_told(all, at))) :
            {String.eq(D.unnamed(at), _) == True{} : Bool}
          Text.text_same(D.unnamed(at))), differ)

# once it is named whether the route at hand is alike
law no_name.at:
  for +hit: Bool
  for +found: Maybe<&2, D.Spot>
  for +all: List<&2, D.Doc>
  for +at: String
  for +path: String
  for +more: List<&2, String>
  for +count: Nat
  for +here: {String.eq(D.unnamed(at), D.unnamed(path)) == hit : Bool}
  for +none: {Maybe.is_some(&2, D.Spot, either_spot(found,
    Bool.pick(Maybe<&2, D.Spot>, hit, Some{D.Spot{count, at}}, None{})))
    == False{} : Bool}
  for ih: @got: {Maybe.is_some(&2, D.Spot, found) == False{} : Bool} ->
    {Shapes.has(path, more) == False{} : Bool}
  {Bool.or(String.eq(path, D.told_as(all, at)), Shapes.has(path, more))
    == False{} : Bool}

def no_name.at(hit, found, all, at, path, more, count, here, none, ih):
  match hit found:
    case False{} None{}:
      %Equal.sym(Bool, String.eq(path, D.told_as(all, at)), False{},
        other_name(String.eq(path, D.told_as(all, at)), all, at, path, {==},
          here)) : {Bool.or(_, Shapes.has(path, more)) == False{} : Bool}
      ih({==})
    case False{} Some{_}:
      Empty.absurd({Bool.or(String.eq(path, D.told_as(all, at)),
        Shapes.has(path, more)) == False{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, none)))
    case True{} Some{_}:
      Empty.absurd({Bool.or(String.eq(path, D.told_as(all, at)),
        Shapes.has(path, more)) == False{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, none)))
    case True{} None{}:
      Empty.absurd({Bool.or(String.eq(path, D.told_as(all, at)),
        Shapes.has(path, more)) == False{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, none)))

# a path none of which has been gone through is not among their names
law no_name:
  for +gone: List<&2, D.Doc>
  for +all: List<&2, D.Doc>
  for +path: String
  for +none: {Maybe.is_some(&2, D.Spot, early(gone, D.unnamed(path)))
    == False{} : Bool}
  {Shapes.has(path, had(gone, all)) == False{} : Bool}

def no_name(gone, all, path, none):
  match gone:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      no_name.at(String.eq(D.unnamed(at), D.unnamed(path)),
        early(more, D.unnamed(path)), all, at, path, had(more, all),
        List.length(&2, D.Doc, more), {==}, none,
        got => no_name(more, all, path, got))

# one route more, once it is named whether its path has been gone through
law paths_step:
  for +found: Maybe<&2, D.Spot>
  for +gone: List<&2, D.Doc>
  for +all: List<&2, D.Doc>
  for +at: String
  for +near: List<&2, D.Keyed>
  for +slow: List<&2, Object.Member()>
  for +fast: List<&2, Object.Member()>
  for +here: {early(gone, D.unnamed(at)) == found : Maybe<&2, D.Spot>}
  for +split: {spot(all, 0n, D.unnamed(at))
    == either_spot(found,
      Some{D.Spot{List.length(&2, D.Doc, gone), at}}) : Maybe<&2, D.Spot>}
  for +inside: {D.keyed.in(near, D.hash(D.unnamed(at), 0), D.unnamed(at), at)
    == D.in.path(all, at) : List<&2, Object.Member()>}
  for +rest: {Object.cells(slow, D.told_as(all, at) <> had(gone, all))
    == D.distinct(fast) : Value.Json}
  {Object.cells(entry(all, D.told_as(all, at)) <> slow, had(gone, all))
    == D.distinct(D.keyed.fresh(spot(all, 0n, D.unnamed(at)),
      List.length(&2, D.Doc, gone), near, D.hash(D.unnamed(at), 0),
      D.unnamed(at), fast)) : Value.Json}

def paths_step(found, gone, all, at, near, slow, fast, here, split, inside, rest):
  match found:
    case Some{D.Spot{+place, +key}}:
      +first = Equal.trans(Maybe<&2, String>, D.first_alike(all, at),
        path_of(spot(all, 0n, D.unnamed(at))), Some{key},
        Equal.sym(Maybe<&2, String>, path_of(spot(all, 0n, D.unnamed(at))),
          D.first_alike(all, at), spot_path(all, 0n, at)),
        Equal.cong(Maybe<&2, D.Spot>, Maybe<&2, String>, xx => path_of(xx),
          spot(all, 0n, D.unnamed(at)), Some{D.Spot{place, key}}, split))
      %Equal.sym(Maybe<&2, D.Spot>, spot(all, 0n, D.unnamed(at)),
        Some{D.Spot{place, key}}, split) :
        {Object.cells(entry(all, D.told_as(all, at)) <> slow, had(gone, all))
          == D.distinct(D.keyed.fresh(_, List.length(&2, D.Doc, gone), near,
            D.hash(D.unnamed(at), 0), D.unnamed(at), fast)) : Value.Json}
      %Equal.sym(Bool, Nat.is_eq(place, List.length(&2, D.Doc, gone)), False{},
        below_other(place, List.length(&2, D.Doc, gone),
          Equal.trans(Bool,
            Nat.is_lt(place, List.length(&2, D.Doc, gone)),
            below(early(gone, D.unnamed(at)), List.length(&2, D.Doc, gone)),
            True{},
            Equal.cong(Maybe<&2, D.Spot>, Bool,
              xx => below(xx, List.length(&2, D.Doc, gone)),
              Some{D.Spot{place, key}}, early(gone, D.unnamed(at)),
              Equal.sym(Maybe<&2, D.Spot>, early(gone, D.unnamed(at)),
                Some{D.Spot{place, key}}, here)),
            early_below(gone, D.unnamed(at))))) :
        {Object.cells(entry(all, D.told_as(all, at)) <> slow, had(gone, all))
          == D.distinct(D.keyed.path(_, key, near, D.hash(D.unnamed(at), 0),
            D.unnamed(at), fast)) : Value.Json}
      %Equal.sym(Bool,
        Shapes.has(D.told_as(all, at), had(gone, all)), True{},
        %Equal.sym(Maybe<&2, String>, D.first_alike(all, at), Some{key},
            first) :
          {Shapes.has(Maybe.default(&2, String, _, at), had(gone, all))
            == True{} : Bool}
        has_name(gone, all, at, key, first,
          Equal.cong(Maybe<&2, D.Spot>, Bool,
            xx => Maybe.is_some(&2, D.Spot, xx),
            early(gone, D.unnamed(at)), Some{D.Spot{place, key}}, here))) :
        {Object.cell(_, D.told_as(all, at),
            Object.object(D.in.path(all, D.told_as(all, at))),
            Object.cells(slow, D.told_as(all, at) <> had(gone, all)))
          == D.distinct(fast) : Value.Json}
      rest
    case None{}:
      +first = Equal.trans(Maybe<&2, String>, D.first_alike(all, at),
        path_of(spot(all, 0n, D.unnamed(at))), Some{at},
        Equal.sym(Maybe<&2, String>, path_of(spot(all, 0n, D.unnamed(at))),
          D.first_alike(all, at), spot_path(all, 0n, at)),
        Equal.cong(Maybe<&2, D.Spot>, Maybe<&2, String>, xx => path_of(xx),
          spot(all, 0n, D.unnamed(at)),
          Some{D.Spot{List.length(&2, D.Doc, gone), at}}, split))
      +named = Equal.cong(Maybe<&2, String>, String,
        xx => Maybe.default(&2, String, xx, at), D.first_alike(all, at),
        Some{at}, first)
      %Equal.sym(Maybe<&2, D.Spot>, spot(all, 0n, D.unnamed(at)),
        Some{D.Spot{List.length(&2, D.Doc, gone), at}}, split) :
        {Object.cells(entry(all, D.told_as(all, at)) <> slow, had(gone, all))
          == D.distinct(D.keyed.fresh(_, List.length(&2, D.Doc, gone), near,
            D.hash(D.unnamed(at), 0), D.unnamed(at), fast)) : Value.Json}
      %Equal.sym(Bool,
        Nat.is_eq(List.length(&2, D.Doc, gone), List.length(&2, D.Doc, gone)),
        True{}, Digits.same_number(List.length(&2, D.Doc, gone))) :
        {Object.cells(entry(all, D.told_as(all, at)) <> slow, had(gone, all))
          == D.distinct(D.keyed.path(_, at, near, D.hash(D.unnamed(at), 0),
            D.unnamed(at), fast)) : Value.Json}
      %Equal.sym(List<&2, Object.Member()>,
        D.keyed.in(near, D.hash(D.unnamed(at), 0), D.unnamed(at), at),
        D.in.path(all, at), inside) :
        {Object.cells(entry(all, D.told_as(all, at)) <> slow, had(gone, all))
          == Value.JPair{at, Object.object(_), D.distinct(fast)} : Value.Json}
      %named :
        {Object.cells(entry(all, D.told_as(all, at)) <> slow, had(gone, all))
          == Value.JPair{_, Object.object(D.in.path(all, _)), D.distinct(fast)}
          : Value.Json}
      %Equal.sym(Bool,
        Shapes.has(D.told_as(all, at), had(gone, all)), False{},
        %Equal.sym(String, D.told_as(all, at), at, named) :
          {Shapes.has(_, had(gone, all)) == False{} : Bool}
        no_name(gone, all, at,
          Equal.cong(Maybe<&2, D.Spot>, Bool,
            xx => Maybe.is_some(&2, D.Spot, xx),
            early(gone, D.unnamed(at)), None{}, here))) :
        {Object.cell(_, D.told_as(all, at),
            Object.object(D.in.path(all, D.told_as(all, at))),
            Object.cells(slow, D.told_as(all, at) <> had(gone, all)))
          == Value.JPair{D.told_as(all, at),
            Object.object(D.in.path(all, D.told_as(all, at))),
            D.distinct(fast)} : Value.Json}
      Equal.cong(Value.Json, Value.Json,
        xx => Value.JPair{D.told_as(all, at),
          Object.object(D.in.path(all, D.told_as(all, at))), xx},
        Object.cells(slow, D.told_as(all, at) <> had(gone, all)),
        D.distinct(fast), rest)

# the paths still to come, after those gone through, in a tree of any depth
law paths_after:
  for +docs: List<&2, D.Doc>
  for +gone: List<&2, D.Doc>
  for +all: List<&2, D.Doc>
  for +depth: Nat
  for +whole: {onto(gone, docs) == all : List<&2, D.Doc>}
  {Object.cells(D.paths(docs, all), had(gone, all))
    == D.distinct(D.keyed.paths(
      D.keyed(docs, List.length(&2, D.Doc, gone)), depth,
      D.grow(depth, 1, D.keyed(all, 0n)))) : Value.Json}

def paths_after(docs, gone, all, depth, whole):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      +mark = D.hash(D.unnamed(at), 0)
      +routes = D.keyed(all, 0n)
      +near = D.leaf(depth, D.grow(depth, 1, routes), 1, mark)
      +narrowed = Equal.sym(List<&2, D.Keyed>, near,
        narrow(depth, 1, routes, mark), leaf_narrow(depth, 1, routes, mark))
      +split = Equal.trans(Maybe<&2, D.Spot>,
        spot(all, 0n, D.unnamed(at)),
        spot(onto(gone, D.Doc{of, at, id, says, inputs, status, answer,
          refused, sends, tag} <> more), 0n, D.unnamed(at)),
        either_spot(early(gone, D.unnamed(at)),
          Some{D.Spot{List.length(&2, D.Doc, gone), at}}),
        Equal.cong(List<&2, D.Doc>, Maybe<&2, D.Spot>,
          xx => spot(xx, 0n, D.unnamed(at)), all, onto(gone,
            D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
              <> more),
          Equal.sym(List<&2, D.Doc>, onto(gone,
            D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
              <> more), all, whole)),
        Equal.trans(Maybe<&2, D.Spot>,
          spot(onto(gone, D.Doc{of, at, id, says, inputs, status, answer,
            refused, sends, tag} <> more), 0n, D.unnamed(at)),
          either_spot(early(gone, D.unnamed(at)),
            spot(
              D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
                <> more, List.length(&2, D.Doc, gone), D.unnamed(at))),
          either_spot(early(gone, D.unnamed(at)),
            Some{D.Spot{List.length(&2, D.Doc, gone), at}}),
          spot_split(gone, D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag} <> more, D.unnamed(at)),
          %Equal.sym(Bool, String.eq(D.unnamed(at), D.unnamed(at)), True{},
              Text.text_same(D.unnamed(at))) :
            {either_spot(early(gone, D.unnamed(at)),
                Bool.pick(Maybe<&2, D.Spot>, _,
                  Some{D.Spot{List.length(&2, D.Doc, gone), at}},
                  spot(more, 1n+List.length(&2, D.Doc, gone), D.unnamed(at))))
              == either_spot(early(gone, D.unnamed(at)),
                Some{D.Spot{List.length(&2, D.Doc, gone), at}})
              : Maybe<&2, D.Spot>}
          {==}))
      +found = Equal.trans(Maybe<&2, D.Spot>,
        D.keyed.first(near, mark, D.unnamed(at)),
        D.keyed.first(routes, mark, D.unnamed(at)),
        spot(all, 0n, D.unnamed(at)),
        %narrowed :
          {D.keyed.first(_, mark, D.unnamed(at))
            == D.keyed.first(routes, mark, D.unnamed(at))
            : Maybe<&2, D.Spot>}
        narrow_first(depth, 1, routes, mark, D.unnamed(at)),
        first_spot(all, 0n, D.unnamed(at)))
      +inside = Equal.trans(List<&2, Object.Member()>,
        D.keyed.in(near, mark, D.unnamed(at), at),
        D.keyed.in(routes, mark, D.unnamed(at), at), D.in.path(all, at),
        %narrowed :
          {D.keyed.in(_, mark, D.unnamed(at), at)
            == D.keyed.in(routes, mark, D.unnamed(at), at)
            : List<&2, Object.Member()>}
        narrow_in(depth, 1, routes, mark, D.unnamed(at), at),
        in_path(all, 0n, at))
      %Equal.sym(Maybe<&2, D.Spot>, D.keyed.first(near, mark, D.unnamed(at)),
        spot(all, 0n, D.unnamed(at)), found) :
        {Object.cells(D.paths(
          D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
            <> more, all), had(gone, all))
          == D.distinct(D.keyed.fresh(_, List.length(&2, D.Doc, gone), near,
            mark, D.unnamed(at),
            D.keyed.paths(D.keyed(more, 1n+List.length(&2, D.Doc, gone)),
              depth, D.grow(depth, 1, routes)))) : Value.Json}
      paths_step(early(gone, D.unnamed(at)), gone, all, at, near,
        D.paths(more, all),
        D.keyed.paths(D.keyed(more, 1n+List.length(&2, D.Doc, gone)), depth,
          D.grow(depth, 1, routes)),
        {==}, split, inside,
        paths_after(more, D.Doc{of, at, id, says, inputs, status, answer,
          refused, sends, tag} <> gone, all, depth, whole))

# the paths as they are made are those the laws speak of
law pathed:
  for +docs: List<&2, D.Doc>
  {D.pathed(D.keyed(docs, 0n)) == Object.object(D.paths(docs, docs))
    : Value.Json}

def pathed(docs):
  +depth = D.depth(List.length(&2, D.Keyed, D.keyed(docs, 0n)))
  Equal.cong(Value.Json, Value.Json, xx => Value.JObj{xx},
    D.distinct(D.keyed.paths(D.keyed(docs, 0n), depth,
      D.grow(depth, 1, D.keyed(docs, 0n)))),
    Object.cells(D.paths(docs, docs), Nil{}),
    Equal.sym(Value.Json, Object.cells(D.paths(docs, docs), Nil{}),
      D.distinct(D.keyed.paths(D.keyed(docs, 0n), depth,
        D.grow(depth, 1, D.keyed(docs, 0n)))),
      paths_after(docs, Nil{}, docs, depth, {==})))

# --- each name for programs once ---

# the spot of the first route with this name, the first of these at this place
def ids.spot(
  docs: List<&2, D.Doc>,
  +place: Nat,
  +name: String
) -> Maybe<&2, D.Spot>:
  match docs:
    case Nil{}:
      None{}
    case Con{D.Doc{_, _, id, _, _, _, _, _, _, _}, more}:
      Bool.pick(Maybe<&2, D.Spot>, String.eq(id, name),
        Some{D.Spot{place, ""}}, ids.spot(more, 1n+place, name))

# the code finds that spot
law ids.first:
  for +docs: List<&2, D.Doc>
  for +place: Nat
  for +name: String
  {D.keyed.first(D.ids.keyed(docs, place), D.hash(name, 0), name)
    == ids.spot(docs, place, name) : Maybe<&2, D.Spot>}

def ids.first(docs, place, name):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      %same_eq(id, name) :
        {D.keyed.first(D.ids.keyed(
            D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
              <> more, place), D.hash(name, 0), name)
          == Bool.pick(Maybe<&2, D.Spot>, _, Some{D.Spot{place, ""}},
            ids.spot(more, 1n+place, name)) : Maybe<&2, D.Spot>}
      spot.at(D.same(U32.is_eq(D.hash(id, 0), D.hash(name, 0)), id, name),
        place, "", Nil{},
        D.keyed.first(D.ids.keyed(more, 1n+place), D.hash(name, 0), name),
        ids.spot(more, 1n+place, name), ids.first(more, 1n+place, name), {==})

# the names of routes gone through, the last first
def ids.had(gone: List<&2, D.Doc>) -> List<&2, String>:
  match gone:
    case Nil{}:
      Nil{}
    case Con{D.Doc{_, _, id, _, _, _, _, _, _, _}, more}:
      id <> ids.had(more)

# the spot of the first with this name among routes gone through, the last
# first
def ids.early(gone: List<&2, D.Doc>, +name: String) -> Maybe<&2, D.Spot>:
  match gone:
    case Nil{}:
      None{}
    case Con{D.Doc{_, _, id, _, _, _, _, _, _, _}, +more}:
      either_spot(ids.early(more, name),
        Bool.pick(Maybe<&2, D.Spot>, String.eq(id, name),
          Some{D.Spot{List.length(&2, D.Doc, more), ""}}, None{}))

# so the first of all of them is one gone through, else one still to come
law ids.split:
  for +gone: List<&2, D.Doc>
  for +rest: List<&2, D.Doc>
  for +name: String
  {ids.spot(onto(gone, rest), 0n, name)
    == either_spot(ids.early(gone, name),
      ids.spot(rest, List.length(&2, D.Doc, gone), name))
    : Maybe<&2, D.Spot>}

def ids.split(gone, rest, name):
  match gone:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      Equal.trans(Maybe<&2, D.Spot>,
        ids.spot(onto(more,
          D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
            <> rest), 0n, name),
        either_spot(ids.early(more, name),
          ids.spot(D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
            <> rest, List.length(&2, D.Doc, more), name)),
        either_spot(ids.early(
          D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
            <> more, name),
          ids.spot(rest, 1n+List.length(&2, D.Doc, more), name)),
        ids.split(more,
          D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
            <> rest, name),
        either_pick(ids.early(more, name), String.eq(id, name),
          D.Spot{List.length(&2, D.Doc, more), ""},
          ids.spot(rest, 1n+List.length(&2, D.Doc, more), name)))

# a route gone through is at a place below those to come
law ids.below:
  for +gone: List<&2, D.Doc>
  for +name: String
  {below(ids.early(gone, name), List.length(&2, D.Doc, gone)) == True{} : Bool}

def ids.below(gone, name):
  match gone:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      below_either(ids.early(more, name), String.eq(id, name), "",
        List.length(&2, D.Doc, more), ids.below(more, name))

# once it is known whether the route at hand has the name
law ids.has.at:
  for +hit: Bool
  for +found: Maybe<&2, D.Spot>
  for +spot: D.Spot
  for +rest: Bool
  for +ih: {rest == Maybe.is_some(&2, D.Spot, found) : Bool}
  {Bool.or(hit, rest) == Maybe.is_some(&2, D.Spot, either_spot(found,
    Bool.pick(Maybe<&2, D.Spot>, hit, Some{spot}, None{}))) : Bool}

def ids.has.at(hit, found, spot, rest, ih):
  match hit found:
    case True{} Some{_}:
      {==}
    case True{} None{}:
      {==}
    case False{} Some{_}:
      ih
    case False{} None{}:
      ih

# a name is among those gone through exactly when one of them has it
law ids.has:
  for +gone: List<&2, D.Doc>
  for +name: String
  {Shapes.has(name, ids.had(gone))
    == Maybe.is_some(&2, D.Spot, ids.early(gone, name)) : Bool}

def ids.has(gone, name):
  match gone:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      %Text.same_back(name, id) :
        {Bool.or(String.eq(name, id), Shapes.has(name, ids.had(more)))
          == Maybe.is_some(&2, D.Spot, either_spot(ids.early(more, name),
            Bool.pick(Maybe<&2, D.Spot>, _,
              Some{D.Spot{List.length(&2, D.Doc, more), ""}}, None{}))) : Bool}
      ids.has.at(String.eq(name, id), ids.early(more, name),
        D.Spot{List.length(&2, D.Doc, more), ""},
        Shapes.has(name, ids.had(more)), ids.has(more, name))

# the name one route keeps, once it is named whether it was had
law ids.one:
  for +found: Maybe<&2, D.Spot>
  for +gone: List<&2, D.Doc>
  for +name: String
  for +here: {ids.early(gone, name) == found : Maybe<&2, D.Spot>}
  {D.ids.kept(either_spot(found,
      Some{D.Spot{List.length(&2, D.Doc, gone), ""}}),
      List.length(&2, D.Doc, gone), name)
    == Bool.pick(String, Shapes.has(name, ids.had(gone)), "", name) : String}

def ids.one(found, gone, name, here):
  match found:
    case Some{D.Spot{+place, +path}}:
      %Equal.sym(Bool, Shapes.has(name, ids.had(gone)), True{},
        Equal.trans(Bool, Shapes.has(name, ids.had(gone)),
          Maybe.is_some(&2, D.Spot, ids.early(gone, name)), True{},
          ids.has(gone, name),
          Equal.cong(Maybe<&2, D.Spot>, Bool,
            xx => Maybe.is_some(&2, D.Spot, xx), ids.early(gone, name),
            Some{D.Spot{place, path}}, here))) :
        {Bool.pick(String, Nat.is_eq(place, List.length(&2, D.Doc, gone)),
          name, "") == Bool.pick(String, _, "", name) : String}
      %Equal.sym(Bool, Nat.is_eq(place, List.length(&2, D.Doc, gone)), False{},
        below_other(place, List.length(&2, D.Doc, gone),
          Equal.trans(Bool,
            Nat.is_lt(place, List.length(&2, D.Doc, gone)),
            below(ids.early(gone, name), List.length(&2, D.Doc, gone)),
            True{},
            Equal.cong(Maybe<&2, D.Spot>, Bool,
              xx => below(xx, List.length(&2, D.Doc, gone)),
              Some{D.Spot{place, path}}, ids.early(gone, name),
              Equal.sym(Maybe<&2, D.Spot>, ids.early(gone, name),
                Some{D.Spot{place, path}}, here)),
            ids.below(gone, name)))) :
        {Bool.pick(String, _, name, "") == "" : String}
      {==}
    case None{}:
      %Equal.sym(Bool, Shapes.has(name, ids.had(gone)), False{},
        Equal.trans(Bool, Shapes.has(name, ids.had(gone)),
          Maybe.is_some(&2, D.Spot, ids.early(gone, name)), False{},
          ids.has(gone, name),
          Equal.cong(Maybe<&2, D.Spot>, Bool,
            xx => Maybe.is_some(&2, D.Spot, xx), ids.early(gone, name),
            None{}, here))) :
        {Bool.pick(String, Nat.is_eq(List.length(&2, D.Doc, gone),
          List.length(&2, D.Doc, gone)), name, "")
          == Bool.pick(String, _, "", name) : String}
      %Equal.sym(Bool,
        Nat.is_eq(List.length(&2, D.Doc, gone), List.length(&2, D.Doc, gone)),
        True{}, Digits.same_number(List.length(&2, D.Doc, gone))) :
        {Bool.pick(String, _, name, "") == name : String}
      {==}

# the names still to come, after those gone through, in a tree of any depth
law ids.after:
  for +docs: List<&2, D.Doc>
  for +gone: List<&2, D.Doc>
  for +all: List<&2, D.Doc>
  for +depth: Nat
  for +whole: {onto(gone, docs) == all : List<&2, D.Doc>}
  {D.ids.once(docs, List.length(&2, D.Doc, gone), depth,
      D.grow(depth, 1, D.ids.keyed(all, 0n)))
    == D.once_ids(docs, ids.had(gone)) : List<&2, D.Doc>}

def ids.after(docs, gone, all, depth, whole):
  match docs:
    case Nil{}:
      {==}
    case Con{D.Doc{+of, +at, +id, +says, +inputs, +status, +answer, +refused, +sends, +tag}, +more}:
      +mark = D.hash(id, 0)
      +routes = D.ids.keyed(all, 0n)
      +near = D.leaf(depth, D.grow(depth, 1, routes), 1, mark)
      +found = Equal.trans(Maybe<&2, D.Spot>,
        D.keyed.first(near, mark, id),
        D.keyed.first(routes, mark, id),
        either_spot(ids.early(gone, id),
          Some{D.Spot{List.length(&2, D.Doc, gone), ""}}),
        %Equal.sym(List<&2, D.Keyed>, near, narrow(depth, 1, routes, mark),
            leaf_narrow(depth, 1, routes, mark)) :
          {D.keyed.first(_, mark, id) == D.keyed.first(routes, mark, id)
            : Maybe<&2, D.Spot>}
        narrow_first(depth, 1, routes, mark, id),
        Equal.trans(Maybe<&2, D.Spot>, D.keyed.first(routes, mark, id),
          ids.spot(all, 0n, id),
          either_spot(ids.early(gone, id),
            Some{D.Spot{List.length(&2, D.Doc, gone), ""}}),
          ids.first(all, 0n, id),
          %whole :
            {ids.spot(_, 0n, id)
              == either_spot(ids.early(gone, id),
                Some{D.Spot{List.length(&2, D.Doc, gone), ""}})
              : Maybe<&2, D.Spot>}
          Equal.trans(Maybe<&2, D.Spot>,
            ids.spot(onto(gone,
              D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
                <> more), 0n, id),
            either_spot(ids.early(gone, id),
              ids.spot(
                D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
                  <> more, List.length(&2, D.Doc, gone), id)),
            either_spot(ids.early(gone, id),
              Some{D.Spot{List.length(&2, D.Doc, gone), ""}}),
            ids.split(gone,
              D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
                <> more, id),
            %Equal.sym(Bool, String.eq(id, id), True{}, Text.text_same(id)) :
              {either_spot(ids.early(gone, id),
                  Bool.pick(Maybe<&2, D.Spot>, _,
                    Some{D.Spot{List.length(&2, D.Doc, gone), ""}},
                    ids.spot(more, 1n+List.length(&2, D.Doc, gone), id)))
                == either_spot(ids.early(gone, id),
                  Some{D.Spot{List.length(&2, D.Doc, gone), ""}})
                : Maybe<&2, D.Spot>}
            {==})))
      %Equal.sym(Maybe<&2, D.Spot>, D.keyed.first(near, mark, id),
        either_spot(ids.early(gone, id),
          Some{D.Spot{List.length(&2, D.Doc, gone), ""}}), found) :
        {D.Doc{of, at, D.ids.kept(_, List.length(&2, D.Doc, gone), id), says,
            inputs, status, answer, refused, sends, tag}
            <> D.ids.once(more, 1n+List.length(&2, D.Doc, gone), depth,
              D.grow(depth, 1, routes))
          == D.once_ids(
            D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
              <> more, ids.had(gone)) : List<&2, D.Doc>}
      %Equal.sym(String,
        D.ids.kept(either_spot(ids.early(gone, id),
          Some{D.Spot{List.length(&2, D.Doc, gone), ""}}),
          List.length(&2, D.Doc, gone), id),
        Bool.pick(String, Shapes.has(id, ids.had(gone)), "", id),
        ids.one(ids.early(gone, id), gone, id, {==})) :
        {D.Doc{of, at, _, says, inputs, status, answer, refused, sends, tag}
            <> D.ids.once(more, 1n+List.length(&2, D.Doc, gone), depth,
              D.grow(depth, 1, routes))
          == D.once_ids(
            D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
              <> more, ids.had(gone)) : List<&2, D.Doc>}
      Equal.cong(List<&2, D.Doc>, List<&2, D.Doc>,
        xx => D.Doc{of, at,
          Bool.pick(String, Shapes.has(id, ids.had(gone)), "", id), says,
          inputs, status, answer, refused, sends, tag} <> xx,
        D.ids.once(more, 1n+List.length(&2, D.Doc, gone), depth,
          D.grow(depth, 1, routes)),
        D.once_ids(more, id <> ids.had(gone)),
        ids.after(more,
          D.Doc{of, at, id, says, inputs, status, answer, refused, sends, tag}
            <> gone, all, depth, whole))

# the names as they are left are those the laws speak of
law unique:
  for +docs: List<&2, D.Doc>
  {D.unique(docs) == D.once_ids(docs, Nil{}) : List<&2, D.Doc>}

def unique(docs):
  ids.after(docs, Nil{}, docs,
    D.depth(List.length(&2, D.Keyed, D.ids.keyed(docs, 0n))), {==})
