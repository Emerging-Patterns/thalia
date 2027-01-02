# proofs of laws/WrongRoutesDoNotCompile.bend
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import 0x0dcd635e47a96b010e60ca265118e226/src/shape.bend as S
import 0x0dcd635e47a96b010e60ca265118e226/src/check.bend as Check
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/map.bend as Map
import 0x0dcd635e47a96b010e60ca265118e226/src/declared.bend as Shapes
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/bools.bend as Bools
import 0x0dcd635e47a96b010e60ca265118e226/src/facts/defs/schemas.bend as Schemas
import ../laws/WrongRoutesDoNotCompile.bend as Laws
import ../laws/defs/Documents.bend as Documents
import ../laws/defs/Refused.bend as Defs
import ../src/declared.bend as Declared
import ../src/document.bend as D
import ../src/route.bend as R
import ../main.bend as T
import ../src/input.bend as I
import ./lemmas/Declared.bend as Sound
import ./lemmas/Fine.bend as Fine

# once it is known whether the status is one
law status_sound:
  for +is_one: Bool
  for +trouble: Maybe<&2, String>
  for +sound: {Declared.status.first(is_one, trouble) == None{}
    : Maybe<&2, String>}
  ({is_one == True{} : Bool} & {trouble == None{} : Maybe<&2, String>})

def status_sound(is_one, trouble, sound):
  match is_one:
    case True{}:
      ({==}, sound)
    case False{}:
      Empty.absurd(({False{} == True{} : Bool}
          & {trouble == None{} : Maybe<&2, String>}),
        Bools.absurd(Equal.cong(Maybe<&2, String>, Bool,
          xx => Maybe.is_some(&2, String, xx),
          Some{"the status is not one that ends an exchange, which are 200 to 599"}, None{},
          sound)))

def Laws.status_right(status, path, inputs, answer, sound):
  status_sound(Declared.is_status(status),
    Declared.trouble(path, inputs, answer), sound)

# nothing for Sound, something for the rest
def sound_is(declared: R.Declaration) -> Type:
  match declared:
    case R.Sound{}:
      Empty
    case _:
      Unit

# RouteDeclaredWrong is not Sound
law routed_wrong:
  for +why: String
  for +same: {R.RouteDeclaredWrong{why} == R.Sound{} : R.Declaration}
  Empty

def routed_wrong(why, same):
  %same : sound_is(_)
  Unit{}

# so a type that says nothing is wrong had no trouble to say
law routed_sound:
  for +trouble: Maybe<&2, String>
  for +served: {T.routed(trouble) == R.Sound{} : R.Declaration}
  {trouble == None{} : Maybe<&2, String>}

def routed_sound(trouble, served):
  match trouble:
    case None{}:
      {==}
    case Some{+why}:
      Empty.absurd({Some{why} == None{} : Maybe<&2, String>},
        routed_wrong(why, served))

# RefusalsDeclaredWrong is not Sound
law refusing_wrong:
  for +why: String
  for +same: {R.RefusalsDeclaredWrong{why} == R.Sound{} : R.Declaration}
  Empty

def refusing_wrong(why, same):
  %same : sound_is(_)
  Unit{}

# so a type that says nothing is wrong had no trouble to say
law refusing_sound:
  for +trouble: Maybe<&2, String>
  for +served: {T.refusing(trouble) == R.Sound{} : R.Declaration}
  {trouble == None{} : Maybe<&2, String>}

def refusing_sound(trouble, served):
  match trouble:
    case None{}:
      {==}
    case Some{+why}:
      Empty.absurd({Some{why} == None{} : Maybe<&2, String>},
        refusing_wrong(why, served))

# HeadersDeclaredWrong is not Sound
law sending_wrong:
  for +why: String
  for +same: {R.HeadersDeclaredWrong{why} == R.Sound{} : R.Declaration}
  Empty

def sending_wrong(why, same):
  %same : sound_is(_)
  Unit{}

# so a type that says nothing is wrong had no trouble to say
law sending_sound:
  for +trouble: Maybe<&2, String>
  for +served: {T.sending(trouble) == R.Sound{} : R.Declaration}
  {trouble == None{} : Maybe<&2, String>}

def sending_sound(trouble, served):
  match trouble:
    case None{}:
      {==}
    case Some{+why}:
      Empty.absurd({Some{why} == None{} : Maybe<&2, String>},
        sending_wrong(why, served))

def Laws.served_type(_title, _version, _routes, _method, _target, _headers, _body):
  {==}

def Laws.served_is_right(status, path, inputs, answer, served):
  routed_sound(Declared.refused(status, path, inputs, answer), served)

def Laws.served_refusals_right(refused, doc, _run, served):
  match doc:
    case D.Doc{_, _, _, _, _, _, _, _, _, _}:
      refusing_sound(T.wrongly(refused, doc), served)

def Laws.served_headers_right(sends, doc, _run, served):
  match doc:
    case D.Doc{_, _, _, _, _, _, _, _, _, _}:
      sending_sound(T.misheaded(sends, doc), served)

def Laws.wrong_says_why(_why):
  (({==}, {==}), {==})

def Laws.path_right(path, inputs, answer, sound):
  (Sound.all_hold(Declared.checks(path, inputs, answer), 0n,
    Fine.listed(path, inputs, answer, sound)),
    Sound.all_hold(Declared.checks(path, inputs, answer), 1n,
    Fine.listed(path, inputs, answer, sound)))

def Laws.names_right(path, inputs, answer, sound):
  (Sound.all_hold(Declared.checks(path, inputs, answer), 2n,
    Fine.listed(path, inputs, answer, sound)),
    (Sound.all_hold(Declared.checks(path, inputs, answer), 3n,
    Fine.listed(path, inputs, answer, sound)),
      (Sound.all_hold(Declared.checks(path, inputs, answer), 4n,
    Fine.listed(path, inputs, answer, sound)),
        (Sound.all_hold(Declared.checks(path, inputs, answer), 5n,
    Fine.listed(path, inputs, answer, sound)),
          (Sound.all_hold(Declared.checks(path, inputs, answer), 6n,
    Fine.listed(path, inputs, answer, sound)),
            Sound.all_hold(Declared.checks(path, inputs, answer), 21n,
    Fine.listed(path, inputs, answer, sound)))))))

def Laws.records_right(path, inputs, answer, sound):
  (Sound.all_hold(Declared.checks(path, inputs, answer), 7n,
    Fine.listed(path, inputs, answer, sound)),
    Sound.all_hold(Declared.checks(path, inputs, answer), 8n,
    Fine.listed(path, inputs, answer, sound)))

def Laws.path_rooted(path, inputs, answer, sound):
  Sound.all_hold(Declared.checks(path, inputs, answer), 9n,
    Fine.listed(path, inputs, answer, sound))

def Laws.path_not_document(path, inputs, answer, sound):
  Sound.all_hold(Declared.checks(path, inputs, answer), 14n,
    Fine.listed(path, inputs, answer, sound))

def Laws.path_braced(path, inputs, answer, sound):
  Sound.all_hold(Declared.checks(path, inputs, answer), 15n,
    Fine.listed(path, inputs, answer, sound))

def Laws.braced_parts(_part, _more):
  {==}

def Laws.path_names_askable(path, inputs, answer, sound):
  Sound.all_hold(Declared.checks(path, inputs, answer), 16n,
    Fine.listed(path, inputs, answer, sound))

def Laws.askable_names(_name, _more):
  {==}

# the names that are looked at are those of the shapes in the inputs
law titles_put_in:
  for +inputs: List<&2, I.Input>
  {Declared.titles(inputs) == Documents.names_put_in(inputs)
    : List<&2, String>}

def titles_put_in(inputs):
  match inputs:
    case Nil{}:
      {==}
    case Con{I.Input{_, S.Field{_, _, _, +shape}}, +more}:
      Equal.cong(List<&2, String>, List<&2, String>,
        others => List.append(&2, String, Schemas.names_in(shape), others),
        Declared.titles(more), Documents.names_put_in(more),
        titles_put_in(more))

def Laws.shape_names_free(path, inputs, answer, sound):
  %titles_put_in(inputs) : {Declared.free(List.append(&2, String,
    Schemas.names_in(answer), _)) == True{} : Bool}
  Sound.all_hold(Declared.checks(path, inputs, answer), 17n,
    Fine.listed(path, inputs, answer, sound))

def Laws.free_names(_name, _more):
  {==}

def Laws.shape_names_writable(path, inputs, answer, sound):
  %titles_put_in(inputs) : {Declared.writable(List.append(&2, String,
    Schemas.names_in(answer), _)) == True{} : Bool}
  Sound.all_hold(Declared.checks(path, inputs, answer), 18n,
    Fine.listed(path, inputs, answer, sound))

def Laws.cookie_names_right(path, inputs, answer, sound):
  Sound.all_hold(Declared.checks(path, inputs, answer), 22n,
    Fine.listed(path, inputs, answer, sound))

def Laws.token_names(_name, _more):
  {==}

def Laws.writable_names(_name, _more):
  {==}

def Laws.lettered_chars(_char, _more):
  {==}

def Laws.inputs_readable(path, inputs, answer, sound):
  (Sound.all_hold(Declared.checks(path, inputs, answer), 10n,
    Fine.listed(path, inputs, answer, sound)),
    (Sound.all_hold(Declared.checks(path, inputs, answer), 11n,
    Fine.listed(path, inputs, answer, sound)),
      (Sound.all_hold(Declared.checks(path, inputs, answer), 12n,
    Fine.listed(path, inputs, answer, sound)),
        (Sound.all_hold(Declared.checks(path, inputs, answer), 13n,
    Fine.listed(path, inputs, answer, sound)),
          Sound.all_hold(Declared.checks(path, inputs, answer), 23n,
    Fine.listed(path, inputs, answer, sound))))))

# a wrong value before others makes all of them wrong
law cons_wrong:
  for -A: Data
  for +one: Check.Read<A>
  for +more: Check.Read<List<&2, A>>
  for +wrong: {Defs.is_wrong(A, one) == True{} : Bool}
  {Defs.is_wrong(List<&2, A>, Check.cons(A, one, more)) == True{} : Bool}

def cons_wrong(A, one, more, wrong):
  match one more:
    case Check.Good{_} _:
      Empty.absurd({Defs.is_wrong(List<&2, A>, Check.cons(A, one, more))
        == True{} : Bool}, Bools.impossible(wrong))
    case Check.Wrong{_} Check.Good{_}:
      {==}
    case Check.Wrong{_} Check.Wrong{_}:
      {==}

# the first of what is wrong is wrong
law first_wrong:
  for -A: Data
  for +got: Check.Read<List<&2, A>>
  for +wrong: {Defs.is_wrong(List<&2, A>, got) == True{} : Bool}
  {Defs.is_wrong(A, Check.first(A, got)) == True{} : Bool}

def first_wrong(A, got, wrong):
  match got:
    case Check.Good{_}:
      Empty.absurd({Defs.is_wrong(A, Check.first(A, got)) == True{} : Bool},
        Bools.impossible(wrong))
    case Check.Wrong{_}:
      {==}

# so is the one there may be of it
law perhaps_wrong:
  for -A: Data
  for +got: Check.Read<List<&2, A>>
  for +wrong: {Defs.is_wrong(List<&2, A>, got) == True{} : Bool}
  {Defs.is_wrong(Maybe<&2, A>, Check.perhaps(A, got)) == True{} : Bool}

def perhaps_wrong(A, got, wrong):
  match got:
    case Check.Good{_}:
      Empty.absurd({Defs.is_wrong(Maybe<&2, A>, Check.perhaps(A, got))
        == True{} : Bool}, Bools.impossible(wrong))
    case Check.Wrong{_}:
      {==}

# two values are wrong when the second is
law both_wrong:
  for -A: Data
  for -B: Data
  for +one: Check.Read<A>
  for +two: Check.Read<B>
  for +wrong: {Defs.is_wrong(B, two) == True{} : Bool}
  {Defs.is_wrong(Sigma<&2, &2, A, _ => B>, Check.both(A, B, one, two))
    == True{} : Bool}

def both_wrong(A, B, one, two, wrong):
  match one two:
    case _ Check.Good{_}:
      Empty.absurd({Defs.is_wrong(Sigma<&2, &2, A, _ => B>,
        Check.both(A, B, one, two)) == True{} : Bool}, Bools.impossible(wrong))
    case Check.Good{_} Check.Wrong{_}:
      {==}
    case Check.Wrong{_} Check.Wrong{_}:
      {==}

# with nothing found on the way, what is wrong stays wrong
law still_wrong:
  for -A: Data
  for +got: Check.Read<A>
  for +wrong: {Defs.is_wrong(A, got) == True{} : Bool}
  {Defs.is_wrong(A, Check.after(A, Nil{}, got)) == True{} : Bool}

def still_wrong(A, got, wrong):
  match got:
    case Check.Good{_}:
      Empty.absurd({Defs.is_wrong(A, Check.after(A, Nil{}, got))
        == True{} : Bool}, Bools.impossible(wrong))
    case Check.Wrong{_}:
      {==}

# a text is no list, whatever is read of its items
law list_refused:
  for -A: Data
  for +txt: String
  for +way: List<&2, Value.Json>
  for +got: Check.Read<A>
  {Defs.is_wrong(A, Check.after(A,
    Check.not.list(Check.At{way, Json.str(txt)}), got)) == True{} : Bool}

def list_refused(A, txt, way, got):
  match got:
    case Check.Good{_}:
      {==}
    case Check.Wrong{_}:
      {==}

# a record is not one text
law record_not_text:
  for +shape: S.Shape
  for +record: {Shapes.is_record(shape) == True{} : Bool}
  {Declared.textual(shape) == False{} : Bool}

def record_not_text(shape, record):
  match shape:
    case S.End{}:
      {==}
    case S.Row{_, _, _, _, _}:
      {==}
    case S.Str{}:
      Empty.absurd({Declared.textual(S.Str{}) == False{} : Bool},
        Bools.impossible(record))
    case S.One{+names}:
      Empty.absurd({Declared.textual(S.One{names}) == False{} : Bool},
        Bools.impossible(record))
    case S.Formed{+form}:
      Empty.absurd({Declared.textual(S.Formed{form}) == False{} : Bool},
        Bools.impossible(record))
    case S.Whole{+low, +high}:
      Empty.absurd({Declared.textual(S.Whole{low, high}) == False{} : Bool},
        Bools.impossible(record))
    case S.Signed{+low, +high}:
      Empty.absurd({Declared.textual(S.Signed{low, high}) == False{} : Bool},
        Bools.impossible(record))
    case S.Dec{}:
      Empty.absurd({Declared.textual(S.Dec{}) == False{} : Bool},
        Bools.impossible(record))
    case S.Flag{}:
      Empty.absurd({Declared.textual(S.Flag{}) == False{} : Bool},
        Bools.impossible(record))
    case S.Many{+of}:
      Empty.absurd({Declared.textual(S.Many{of}) == False{} : Bool},
        Bools.impossible(record))
    case S.Opt{+of}:
      Empty.absurd({Declared.textual(S.Opt{of}) == False{} : Bool},
        Bools.impossible(record))
    case S.Named{+name, +of}:
      Empty.absurd({Declared.textual(S.Named{name, of}) == False{} : Bool},
        Bools.impossible(record))
    case S.Obj{}:
      Empty.absurd({Declared.textual(S.Obj{}) == False{} : Bool},
        Bools.impossible(record))
    case S.Strict{+of}:
      Empty.absurd({Declared.textual(S.Strict{of}) == False{} : Bool},
        Bools.impossible(record))
    case S.Dict{+of}:
      Empty.absurd({Declared.textual(S.Dict{of}) == False{} : Bool},
        Bools.impossible(record))
    case S.Any{}:
      Empty.absurd({Declared.textual(S.Any{}) == False{} : Bool},
        Bools.impossible(record))

# as `text_refused`, of the list of one that `read` is given
law read_refused:
  for +shape: S.Shape
  for +txt: String
  for +way: List<&2, Value.Json>
  for +proper: {Shapes.proper(shape) == True{} : Bool}
  for +other: {Declared.textual(shape) == False{} : Bool}
  {Defs.is_wrong(List<&2, S.Of(shape)>,
    Check.read(shape, [Check.At{way, Json.str(txt)}])) == True{} : Bool}

def read_refused(shape, txt, way, proper, other):
  match shape:
    case S.Str{}:
      Empty.absurd({Defs.is_wrong(List<&2, S.Of(S.Str{})>,
        Check.read(S.Str{}, [Check.At{way, Json.str(txt)}])) == True{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, other)))
    case S.One{+names}:
      Empty.absurd({Defs.is_wrong(List<&2, S.Of(S.One{names})>,
        Check.read(S.One{names}, [Check.At{way, Json.str(txt)}])) == True{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, other)))
    case S.Formed{+form}:
      Empty.absurd({Defs.is_wrong(List<&2, S.Of(S.Formed{form})>,
        Check.read(S.Formed{form}, [Check.At{way, Json.str(txt)}])) == True{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, other)))
    case S.Whole{+low, +high}:
      Empty.absurd({Defs.is_wrong(List<&2, S.Of(S.Whole{low, high})>,
        Check.read(S.Whole{low, high}, [Check.At{way, Json.str(txt)}])) == True{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, other)))
    case S.Signed{+low, +high}:
      Empty.absurd({Defs.is_wrong(List<&2, S.Of(S.Signed{low, high})>,
        Check.read(S.Signed{low, high}, [Check.At{way, Json.str(txt)}])) == True{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, other)))
    case S.Dec{}:
      Empty.absurd({Defs.is_wrong(List<&2, S.Of(S.Dec{})>,
        Check.read(S.Dec{}, [Check.At{way, Json.str(txt)}])) == True{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, other)))
    case S.Flag{}:
      Empty.absurd({Defs.is_wrong(List<&2, S.Of(S.Flag{})>,
        Check.read(S.Flag{}, [Check.At{way, Json.str(txt)}])) == True{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, other)))
    case S.Any{}:
      Empty.absurd({Defs.is_wrong(List<&2, S.Of(S.Any{})>,
        Check.read(S.Any{}, [Check.At{way, Json.str(txt)}])) == True{} : Bool},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, other)))
    case S.Many{+of}:
      cons_wrong(List<&2, S.Of(of)>,
        Check.after(List<&2, S.Of(of)>,
          Check.not.list(Check.At{way, Json.str(txt)}),
          Check.read(of, Check.items(Check.At{way, Json.str(txt)}))),
        Check.Good{Nil{}},
        list_refused(List<&2, S.Of(of)>, txt, way,
          Check.read(of, Check.items(Check.At{way, Json.str(txt)}))))
    case S.Opt{+of}:
      cons_wrong(Maybe<&2, S.Of(of)>,
        Check.perhaps(S.Of(of),
          Check.read(of, [Check.At{way, Json.str(txt)}])),
        Check.Good{Nil{}},
        perhaps_wrong(S.Of(of),
          Check.read(of, [Check.At{way, Json.str(txt)}]),
          read_refused(of, txt, way, proper, other)))
    case S.Named{_, +of}:
      cons_wrong(S.Of(of),
        Check.first(S.Of(of), Check.read(of, [Check.At{way, Json.str(txt)}])),
        Check.Good{Nil{}},
        first_wrong(S.Of(of), Check.read(of, [Check.At{way, Json.str(txt)}]),
          read_refused(of, txt, way, proper, other)))
    case S.Strict{+of}:
      cons_wrong(S.Of(of),
        Check.first(S.Of(of), Check.read(of, [Check.At{way, Json.str(txt)}])),
        Check.Good{Nil{}},
        first_wrong(S.Of(of), Check.read(of, [Check.At{way, Json.str(txt)}]),
          read_refused(of, txt, way,
            Bools.right(Shapes.is_record(of), Shapes.proper(of), proper),
            record_not_text(of, Bools.left(Shapes.is_record(of), Shapes.proper(of), proper)))))
    case S.Dict{+of}:
      %Equal.sym(Check.Read<List<&2, S.Of(S.Dict{of})>>, Check.read(S.Dict{of}, [Check.At{way, Json.str(txt)}]),
          Check.Wrong{[Check.wrong("dict_type", way, "Input should be a valid dictionary", Json.str(txt), Nil{})]},
          Map.not_object(of, way, Json.str(txt), {==})) :
        {Defs.is_wrong(List<&2, S.Of(S.Dict{of})>, _) == True{} : Bool}
      {==}
    case S.Obj{}:
      {==}
    case S.End{}:
      {==}
    case S.Row{+name, _, +presence, +of, +rest}:
      +record = {Bools.left(Shapes.is_record(rest),
        Bool.not(Shapes.has(name, Shapes.names(rest))),
        Bools.left(Bool.and(Shapes.is_record(rest),
          Bool.not(Shapes.has(name, Shapes.names(rest)))),
          Bool.and(Shapes.proper(of), Shapes.proper(rest)), proper))
        : {Shapes.is_record(rest) == True{} : Bool}}
      +inner = {Bools.right(Shapes.proper(of), Shapes.proper(rest),
        Bools.right(Bool.and(Shapes.is_record(rest),
          Bool.not(Shapes.has(name, Shapes.names(rest)))),
          Bool.and(Shapes.proper(of), Shapes.proper(rest)), proper))
        : {Shapes.proper(rest) == True{} : Bool}}
      +own = {Check.after(S.Held(presence, S.Of(of)),
        Check.repeated(Json.str(name) <> way, Json.str(txt), name),
        Check.own(S.Of(of), presence, way,
          Check.member(Json.str(txt), name), Check.At{way, Json.str(txt)},
          Check.read(of, Check.given(S.sent(presence, of), Json.str(name) <> way,
            Check.member(Json.str(txt), name)))))
        : Check.Read<S.Held(presence, S.Of(of))>}
      +others = {Check.first(S.Of(rest),
        Check.read(rest, [Check.At{way, Json.str(txt)}]))
        : Check.Read<S.Of(rest)>}
      cons_wrong(Sigma<&2, &2, S.Held(presence, S.Of(of)), _ => S.Of(rest)>,
        Check.both(S.Held(presence, S.Of(of)), S.Of(rest), own, others),
        Check.Good{Nil{}},
        both_wrong(S.Held(presence, S.Of(of)), S.Of(rest), own, others,
          first_wrong(S.Of(rest),
            Check.read(rest, [Check.At{way, Json.str(txt)}]),
            read_refused(rest, txt, way, inner,
              record_not_text(rest, record)))))

def Laws.text_refused(shape, txt, way, input, proper, other):
  still_wrong(S.Of(shape),
    Check.first(S.Of(shape), Check.read(shape, [Check.At{way, Json.str(txt)}])),
    first_wrong(S.Of(shape), Check.read(shape, [Check.At{way, Json.str(txt)}]),
      read_refused(shape, txt, way, proper, other)))
