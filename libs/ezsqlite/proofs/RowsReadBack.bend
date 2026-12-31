# proofs of laws/RowsReadBack.bend
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/defs/values.bend as Values
import ../src/reply.bend as R
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/shape.bend as S
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/check.bend as Check
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/declared.bend as Declared
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/bools.bend as Bools
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/reads.bend as Reads
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/round_trip.bend as RoundTrip
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/rows.bend as Fields
import 0x88ca80229914d32ca7fe373fd1d1be7c/src/facts/writes.bend as Writes
import ../src/query.bend as Q
import ../src/rows.bend as Rows
import ../laws/RowsReadBack.bend as Laws
import ../laws/defs/Columns.bend as Columns

def Laws.text_as_it_is(txt):
  {==}

def Laws.null_is_nothing(kept):
  match kept:
    case Q.Txt{}:
      {==}
    case Q.Num{}:
      {==}
    case Q.Bit{}:
      {==}
    case Q.Json{}:
      {==}

# --- a field ---

# what an optional field's column gives is what was written of it
law optional_same:
  for +nullable: Bool
  for +way: List<&2, Value.Json>
  for +values: List<&2, Value.Json>
  for +short: {Writes.short(values) == True{} : Bool}
  for +told: {Bool.or(nullable, Values.told(values)) == True{} : Bool}
  for +full: {Columns.full(nullable, S.Optional{}, values) == True{} : Bool}
  {RoundTrip.values.of(Check.given(
    Bool.pick(S.Presence, nullable, S.Needed{}, S.Optional{}), way, Some{S.head(values)}))
    == values : List<&2, Value.Json>}

def optional_same(nullable, way, values, short, told, full):
  match nullable values:
    case False{} +values:
      RoundTrip.perhaps_same(values, way, short, told)
    case True{} Con{_, Nil{}}:
      {==}
    case True{} Nil{}:
      Empty.absurd({[Value.JNull{}] == Nil{} : List<&2, Value.Json>},
        Bools.impossible(full))
    case True{} Con{+value, Con{+next, +more}}:
      Empty.absurd({[value] == value <> next <> more : List<&2, Value.Json>},
        Bools.impossible(short))

# whether a presence is that of a field that may be left out
def left(presence: S.Presence) -> Bool:
  match presence:
    case S.Omittable{}:
      True{}
    case _:
      False{}

# what is given for a field is what was written of it, null for nothing, in a
# presence that a column is read by
law given_same:
  for +presence: S.Presence
  for +of: S.Shape
  for +way: List<&2, Value.Json>
  for +values: List<&2, Value.Json>
  for +short: {Writes.short(values) == True{} : Bool}
  for +told: {Values.told.in(presence, of, values) == True{} : Bool}
  for +there: {Writes.there(presence, values) == True{} : Bool}
  for +full: {Columns.full(S.nullable(of), presence, values) == True{} : Bool}
  for +read: {left(presence) == False{} : Bool}
  {RoundTrip.values.of(Check.given(S.sent(presence, of), way, Some{S.head(values)}))
    == values : List<&2, Value.Json>}

def given_same(presence, of, way, values, short, told, there, full, read):
  match presence values:
    case S.Omittable{} values:
      Empty.absurd({RoundTrip.values.of(Check.given(S.Omittable{}, way, Some{S.head(values)})) == values
        : List<&2, Value.Json>}, Bools.impossible(Equal.sym(Bool, True{}, False{}, read)))
    case S.Optional{} +values:
      optional_same(S.nullable(of), way, values, short, told, full)
    case S.Needed{} Con{_, Nil{}}:
      {==}
    case S.Or{_} Con{_, Nil{}}:
      {==}
    case S.Needed{} Nil{}:
      Empty.absurd({[Value.JNull{}] == Nil{} : List<&2, Value.Json>},
        Bools.impossible(there))
    case S.Or{_} Nil{}:
      Empty.absurd({[Value.JNull{}] == Nil{} : List<&2, Value.Json>},
        Bools.impossible(there))
    case S.Needed{} Con{+value, Con{+next, +more}}:
      Empty.absurd({[value] == value <> next <> more : List<&2, Value.Json>},
        Bools.impossible(short))
    case S.Or{_} Con{+value, Con{+next, +more}}:
      Empty.absurd({[value] == value <> next <> more : List<&2, Value.Json>},
        Bools.impossible(short))

# and nothing is lacking
law not_lacking:
  for +presence: S.Presence
  for +way: List<&2, Value.Json>
  for +value: Value.Json
  {Check.lacking(presence, way, Some{value}, Json.null()) == Nil{}
    : List<&2, Value.Json>}

def not_lacking(presence, way, value):
  match presence:
    case S.Optional{}:
      {==}
    case S.Needed{}:
      {==}
    case S.Or{_}:
      {==}
    case S.Omittable{}:
      {==}

# what a column holds of a field that may be left out, it holds of an optional one
law left_told:
  for +nullable: Bool
  for +values: List<&2, Value.Json>
  for +held: {Columns.full(nullable, S.Omittable{}, values) == True{} : Bool}
  {Bool.or(nullable, Values.told(values)) == True{} : Bool}

def left_told(nullable, values, held):
  match nullable:
    case True{}:
      {==}
    case False{}:
      held

law left_stored:
  for +nullable: Bool
  for +values: List<&2, Value.Json>
  for +held: {Columns.full(nullable, S.Omittable{}, values) == True{} : Bool}
  {Columns.full(nullable, S.Optional{}, values) == True{} : Bool}

def left_stored(nullable, values, held):
  match nullable values:
    case True{} Nil{}:
      held
    case True{} Con{_, _}:
      {==}
    case False{} values:
      {==}

# a column that is read as its field gives its value
law field_checked:
  for +presence: S.Presence
  for +of: S.Shape
  for +name: String
  for +value: S.Held(presence, S.Of(of))
  for +cell: Rows.Cell
  for +proper: {Declared.proper(of) == True{} : Bool}
  for +fit: {Values.fit(of, S.held(presence, S.Of(of), value)) == True{} : Bool}
  for +told: {Values.told.in(presence, of,
    S.write(of, S.held(presence, S.Of(of), value))) == True{} : Bool}
  for +stored: {Columns.stored(presence, of, value) == True{} : Bool}
  for +plain: {Values.plain(of, S.held(presence, S.Of(of), value)) == True{}
    : Bool}
  for +says: {Rows.said(Q.kept(of), cell)
    == Some{Columns.json(presence, of, value)} : Maybe<&2, Value.Json>}
  for +on: {Rows.column(presence, of, [Json.str(name)], Columns.json(presence, of, value))
    == Check.field(presence, of, [Json.str(name)], Some{Columns.json(presence, of, value)}, Json.null())
    : Check.Read<S.Held(presence, S.Of(of))>}
  for +read: {left(presence) == False{} : Bool}
  {Rows.field(presence, of, name, cell) == Check.Good{value}
    : Check.Read<S.Held(presence, S.Of(of))>}

def field_checked(presence, of, name, value, cell, proper, fit, told, stored, plain, says, on, read):
  +held = {S.held(presence, S.Of(of), value) : List<&2, S.Of(of)>}
  +json = {Columns.json(presence, of, value) : Value.Json}
  +way = {[Json.str(name)] : List<&2, Value.Json>}
  +ats = {Check.given(S.sent(presence, of), way, Some{json}) : List<&2, Check.At>}
  Equal.trans(Check.Read<S.Held(presence, S.Of(of))>,
    Rows.field(presence, of, name, cell),
    Check.field(presence, of, way, Some{json}, Json.null()), Check.Good{value},
    Equal.trans(Check.Read<S.Held(presence, S.Of(of))>, Rows.field(presence, of, name, cell),
      Rows.column(presence, of, way, json), Check.field(presence, of, way, Some{json}, Json.null()),
      Equal.cong(Maybe<&2, Value.Json>, Check.Read<S.Held(presence, S.Of(of))>,
        xx => Rows.field.on(presence, of, way, xx), Rows.said(Q.kept(of), cell),
        Some{json}, says), on),
    Reads.after_good(S.Held(presence, S.Of(of)),
      Check.lacking(presence, way, Some{json}, Json.null()),
      Check.held(presence, S.Of(of), Check.read(of, ats)), value,
      not_lacking(presence, way, json),
      Reads.held_good(presence, S.Of(of), value, Check.read(of, ats),
        Reads.reads_good(of, ats, held,
          RoundTrip.written(of, held, ats, proper, fit, plain,
            given_same(presence, of, way, S.write(of, held),
              Writes.short_held(of, presence, value), told,
              Writes.held_there(of, presence, value), stored, read))))))

# a field whose column says its value is read as it
law field_back:
  for +presence: S.Presence
  for +of: S.Shape
  for +name: String
  for +value: S.Held(presence, S.Of(of))
  for +cell: Rows.Cell
  for +proper: {Declared.proper(of) == True{} : Bool}
  for +fit: {Values.fit(of, S.held(presence, S.Of(of), value)) == True{} : Bool}
  for +told: {Values.told.in(presence, of,
    S.write(of, S.held(presence, S.Of(of), value))) == True{} : Bool}
  for +stored: {Columns.stored(presence, of, value) == True{} : Bool}
  for +plain: {Values.plain(of, S.held(presence, S.Of(of), value)) == True{}
    : Bool}
  for +says: {Rows.said(Q.kept(of), cell)
    == Some{Columns.json(presence, of, value)} : Maybe<&2, Value.Json>}
  {Rows.field(presence, of, name, cell) == Check.Good{value}
    : Check.Read<S.Held(presence, S.Of(of))>}

def field_back(presence, of, name, value, cell, proper, fit, told, stored, plain, says):
  match presence:
    case S.Needed{}:
      field_checked(S.Needed{}, of, name, value, cell, proper, fit, told, stored, plain, says, {==}, {==})
    case S.Optional{}:
      field_checked(S.Optional{}, of, name, value, cell, proper, fit, told, stored, plain, says, {==}, {==})
    case S.Or{+other}:
      field_checked(S.Or{other}, of, name, value, cell, proper, fit, told, stored, plain, says, {==}, {==})
    case S.Omittable{}:
      +said = {Rows.said(Q.kept(of), cell) : Maybe<&2, Value.Json>}
      +json = {Columns.json(S.Omittable{}, of, value) : Value.Json}
      +way = {[Json.str(name)] : List<&2, Value.Json>}
      Equal.trans(Check.Read<Maybe<&2, S.Of(of)>>, Rows.field(S.Omittable{}, of, name, cell),
        Rows.field.on(S.Optional{}, of, way, Some{json}), Check.Good{value},
        Equal.cong(Maybe<&2, Value.Json>, Check.Read<Maybe<&2, S.Of(of)>>,
          xx => Rows.field.on(S.Omittable{}, of, way, xx), said, Some{json}, says),
        Equal.trans(Check.Read<Maybe<&2, S.Of(of)>>, Rows.field.on(S.Optional{}, of, way, Some{json}),
          Rows.field(S.Optional{}, of, name, cell), Check.Good{value},
          Equal.cong(Maybe<&2, Value.Json>, Check.Read<Maybe<&2, S.Of(of)>>,
            xx => Rows.field.on(S.Optional{}, of, way, xx), Some{json}, said,
            Equal.sym(Maybe<&2, Value.Json>, said, Some{json}, says)),
          field_checked(S.Optional{}, of, name, value, cell, proper, fit,
            left_told(S.nullable(of), S.write(of, S.some(S.Of(of), value)), stored),
            left_stored(S.nullable(of), S.write(of, S.some(S.Of(of), value)), stored), plain, says, {==}, {==})))

# --- a row ---

# a row whose columns hold a record is read as it
law record_back:
  for +gives: S.Shape
  for +row: S.Of(gives)
  for +cells: List<&2, Rows.Cell>
  for +proper: {Declared.proper(gives) == True{} : Bool}
  for +fit: {Values.fit(gives, [row]) == True{} : Bool}
  for +plain: {Values.plain(gives, [row]) == True{} : Bool}
  for hold: Columns.Hold(gives, row, cells)
  {Rows.record(gives, cells) == Check.Good{row} : Check.Read<S.Of(gives)>}

def record_back(gives, row, cells, proper, fit, plain, hold):
  match gives row cells:
    case S.Strict{+of} +row +cells:
      record_back(of, row, cells,
        Bools.right(Declared.is_record(of), Declared.proper(of), proper),
        Bools.left(Values.fit(of, [row]), True{}, fit),
        Bools.left(Values.plain(of, [row]), True{}, plain), hold)
    case S.Named{_, +of} +row +cells:
      record_back(of, row, cells, proper,
        Bools.left(Values.fit(of, [row]), True{}, fit),
        Bools.left(Values.plain(of, [row]), True{}, plain), hold)
    case S.Row{+name, _, +presence, +of, +rest} Tuple{+value, +others}
      Con{+cell, +more}:
      (says, kept) = hold
      (stored, holds) = kept
      +held = {S.held(presence, S.Of(of), value) : List<&2, S.Of(of)>}
      +fits = Bools.left(Bool.and(Values.fit(of, held),
        Values.fit(rest, [others])), True{}, fit)
      +plains = Bools.left(Bool.and(Bool.and(
        Values.told.in(presence, of, S.write(of, held)), Values.plain(of, held)),
        Values.plain(rest, [others])), True{}, plain)
      +first = Bools.left(Bool.and(
        Values.told.in(presence, of, S.write(of, held)), Values.plain(of, held)),
        Values.plain(rest, [others]), plains)
      Reads.both_good(S.Held(presence, S.Of(of)), S.Of(rest),
        Rows.field(presence, of, name, cell), Rows.record(rest, more), value,
        others,
        field_back(presence, of, name, value, cell,
          Fields.inside(name, of, rest, proper),
          Bools.left(Values.fit(of, held), Values.fit(rest, [others]), fits),
          Bools.left(Values.told.in(presence, of, S.write(of, held)),
            Values.plain(of, held), first),
          stored,
          Bools.right(Values.told.in(presence, of, S.write(of, held)),
            Values.plain(of, held), first), says),
        record_back(rest, others, more, Fields.proper(name, of, rest, proper),
          Bools.right(Values.fit(of, held), Values.fit(rest, [others]), fits),
          Bools.right(Bool.and(Values.told.in(presence, of, S.write(of, held)),
            Values.plain(of, held)), Values.plain(rest, [others]), plains),
          holds))
    case S.End{} Unit{} Nil{}:
      {==}
    case S.Str{} +row +cells:
      Empty.absurd({Rows.record(S.Str{}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.Str{})>}, hold)
    case S.One{+names} +row +cells:
      Empty.absurd({Rows.record(S.One{names}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.One{names})>}, hold)
    case S.Formed{+form} +row +cells:
      Empty.absurd({Rows.record(S.Formed{form}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.Formed{form})>}, hold)
    case S.Whole{+low, +high} +row +cells:
      Empty.absurd({Rows.record(S.Whole{low, high}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.Whole{low, high})>}, hold)
    case S.Signed{+low, +high} +row +cells:
      Empty.absurd({Rows.record(S.Signed{low, high}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.Signed{low, high})>}, hold)
    case S.Dec{} +row +cells:
      Empty.absurd({Rows.record(S.Dec{}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.Dec{})>}, hold)
    case S.Flag{} +row +cells:
      Empty.absurd({Rows.record(S.Flag{}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.Flag{})>}, hold)
    case S.Many{+of} +row +cells:
      Empty.absurd({Rows.record(S.Many{of}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.Many{of})>}, hold)
    case S.Dict{+of} +row +cells:
      Empty.absurd({Rows.record(S.Dict{of}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.Dict{of})>}, hold)
    case S.Opt{+of} +row +cells:
      Empty.absurd({Rows.record(S.Opt{of}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.Opt{of})>}, hold)
    case S.Obj{} +row +cells:
      Empty.absurd({Rows.record(S.Obj{}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.Obj{})>}, hold)
    case S.Any{} +row +cells:
      Empty.absurd({Rows.record(S.Any{}, cells) == Check.Good{row}
        : Check.Read<S.Of(S.Any{})>}, hold)
    case S.End{} Unit{} Con{+cell, +more}:
      Empty.absurd({Rows.record(S.End{}, cell <> more) == Check.Good{Unit{}}
        : Check.Read<Unit>}, hold)
    case S.Row{+name, +says, +presence, +of, +rest} +row Nil{}:
      Empty.absurd({Rows.record(S.Row{name, says, presence, of, rest}, Nil{})
        == Check.Good{row}
        : Check.Read<S.Of(S.Row{name, says, presence, of, rest})>}, hold)

# --- the rows ---

# rows that hold records are read as them, after those that were seen
law more_back:
  for +most: Nat
  for +gives: S.Shape
  for +rows: List<&2, S.Of(gives)>
  for +coming: Columns.Coming()
  for +seen: List<&2, S.Of(gives)>
  for +proper: {Declared.proper(gives) == True{} : Bool}
  for hold: Columns.All(gives, rows, coming)
  {Columns.read(most, gives, seen, coming)
    == Done{List.reverse.go(&2, S.Of(gives), seen,
      List.take(&2, S.Of(gives), rows, most))}
    : R.Reply(List<&2, S.Of(gives)>)}

# reading one row and then the others
law one_more:
  for +most: Nat
  for +gives: S.Shape
  for +row: S.Of(gives)
  for +cells: List<&2, Rows.Cell>
  for +coming: Columns.Coming()
  for +seen: List<&2, S.Of(gives)>
  for +read: {Rows.record(gives, cells) == Check.Good{row}
    : Check.Read<S.Of(gives)>}
  {Columns.read(1n+most, gives, seen, cells <> coming)
    == Columns.read(most, gives, row <> seen, coming)
    : R.Reply(List<&2, S.Of(gives)>)}

def one_more(most, gives, row, cells, coming, seen, read):
  Equal.cong(Check.Read<S.Of(gives)>, R.Reply(List<&2, S.Of(gives)>),
    xx => Columns.answer(R.Reply(List<&2, S.Of(gives)>),
      Rows.with(~Columns.Act, ~Columns.pure, S.Of(gives), seen,
        seen => Rows.rows(~Columns.Act, ~Columns.pure, ~Columns.bind,
          ~Columns.next, ~Columns.cells, most, gives, 0, seen), xx)(coming)),
    Rows.record(gives, cells), Check.Good{row}, read)

def more_back(most, gives, rows, coming, seen, proper, hold):
  match most rows coming:
    case 0n Nil{} _:
      {==}
    case 0n Con{_, _} _:
      {==}
    case 1n+most Nil{} Nil{}:
      {==}
    case 1n+most Nil{} Con{+cells, +coming}:
      Empty.absurd({Columns.read(1n+most, gives, seen, cells <> coming)
        == Done{List.reverse(&2, S.Of(gives), seen)}
        : R.Reply(List<&2, S.Of(gives)>)}, hold)
    case 1n+most Con{+row, +rows} Nil{}:
      Empty.absurd({Columns.read(1n+most, gives, seen, Nil{})
        == Done{List.reverse.go(&2, S.Of(gives), seen,
          row <> List.take(&2, S.Of(gives), rows, most))}
        : R.Reply(List<&2, S.Of(gives)>)}, hold)
    case 1n+most Con{+row, +rows} Con{+cells, +coming}:
      (fit, holds) = hold
      (plain, holds) = holds
      (holds, others) = holds
      Equal.trans(R.Reply(List<&2, S.Of(gives)>),
        Columns.read(1n+most, gives, seen, cells <> coming),
        Columns.read(most, gives, row <> seen, coming),
        Done{List.reverse.go(&2, S.Of(gives), seen,
          row <> List.take(&2, S.Of(gives), rows, most))},
        one_more(most, gives, row, cells, coming, seen,
          record_back(gives, row, cells, proper, fit, plain, holds)),
        more_back(most, gives, rows, coming, row <> seen, proper, others))

def Laws.rows_back(most, gives, rows, coming, proper, hold):
  more_back(most, gives, rows, coming, Nil{}, proper, hold)
