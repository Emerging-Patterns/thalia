# Rows whose columns the laws can see: what the rows of a statement are read
# from instead of SQLite.
import Base
import ezjson@1.14.0.0/src/value.bend as Value
import 0x2fe213fc28ca43d961ca4769e2026d80/src/facts/defs/values.bend as Values
import ../../src/reply.bend as R
import 0x2fe213fc28ca43d961ca4769e2026d80/src/shape.bend as S
import ../../src/query.bend as Q
import ../../src/rows.bend as Rows

# the rows that are still to come, each by its columns
def Coming() -> Data:
  List<&2, List<&2, Rows.Cell>>

# what is done with them, instead of IO
def Act(-A: Type) -> Type:
  Coming() -> Coming() & A

# a value, with nothing done
def pure(-A: Type, value: A) -> Act(A):
  coming => (coming, value)

def bind.on(
  -A: Type,
  -B: Type,
  got: Coming() & A,
  go: A -> Act(B)
) -> Coming() & B:
  (coming, value) = got
  go(value)(coming)

# one thing done and then the next
def bind(-A: Type, -B: Type, act: Act(A), go: A -> Act(B)) -> Act(B):
  coming => bind.on(A, B, act(coming), go)

# there is a next row while any is to come
def next.of(coming: Coming()) -> Coming() & R.Reply(Bool):
  match coming:
    case Nil{}:
      (Nil{}, Done{False{}})
    case Con{cells, more}:
      (cells <> more, Done{True{}})

# whether there is a next row, as an action
def next(_statement: U32) -> Act(R.Reply(Bool)):
  coming => next.of(coming)

# whose columns are taken
def cells.of(coming: Coming()) -> Coming() & List<&2, Rows.Cell>:
  match coming:
    case Nil{}:
      (Nil{}, Nil{})
    case Con{cells, more}:
      (more, cells)

# a row's columns, as an action
def cells(_statement: U32, _columns: Nat) -> Act(List<&2, Rows.Cell>):
  coming => cells.of(coming)

# an action's value, without the rows it left
def answer(-A: Type, got: Coming() & A) -> A:
  (_coming, value) = got
  value

# what is read of them, `most` at most, after those that were seen
def read(
  most: Nat,
  +gives: S.Shape,
  seen: List<&2, S.Of(gives)>,
  coming: Coming()
) -> R.Reply(List<&2, S.Of(gives)>):
  answer(R.Reply(List<&2, S.Of(gives)>),
    Rows.rows(~Act, ~pure, ~bind, ~next, ~cells, most, gives, 0, seen)(coming))

# a field's value in JSON; null when it may be missing and is
def json(
  +presence: S.Presence,
  +of: S.Shape,
  value: S.Held(presence, S.Of(of))
) -> Value.Json:
  S.head(S.write(of, S.held(presence, S.Of(of), value)))

# whether a column can hold what is written of a field's value: nothing written
# is no value of an optional field that may be null; and in the column of one
# that may be left out, whose shape isn't nullable, NULL is nothing, so its
# value is no null
def full(nullable: Bool, presence: S.Presence, values: List<&2, Value.Json>) -> Bool:
  match nullable presence values:
    case True{} S.Optional{} Nil{}:
      False{}
    case True{} S.Omittable{} Nil{}:
      False{}
    case False{} S.Omittable{} values:
      Values.told(values)
    case _ _ _:
      True{}

# whether a column can hold a field's value. NULL in the column of a field that
# is optional and nullable is that null, so such a field of a row is never
# missing: there is no column for None
def stored(
  +presence: S.Presence,
  +of: S.Shape,
  value: S.Held(presence, S.Of(of))
) -> Bool:
  full(S.nullable(of), presence, S.write(of, S.held(presence, S.Of(of), value)))

# when a row's columns hold a record: each says its field's value in JSON
def Hold(gives: S.Shape, row: S.Of(gives), cells: List<&2, Rows.Cell>) -> Type:
  match gives row cells:
    case S.Named{_, of} row cells:
      Hold(of, row, cells)
    case S.Strict{of} row cells:
      Hold(of, row, cells)
    case S.Row{_, _, +presence, +of, rest} Tuple{value, others} Con{cell, more}:
      {Rows.said(Q.kept(of), cell) == Some{json(presence, of, value)}
        : Maybe<&2, Value.Json>}
        & {stored(presence, of, value) == True{} : Bool} & Hold(rest, others, more)
    case S.End{} _ Nil{}:
      Unit
    case _ _ _:
      Empty

# when rows hold records that fit their shape, one each and in order
def All(+gives: S.Shape, rows: List<&2, S.Of(gives)>, coming: Coming()) -> Type:
  match rows coming:
    case Nil{} Nil{}:
      Unit
    case Con{+row, rows} Con{cells, coming}:
      {Values.fit(gives, [row]) == True{} : Bool}
        & {Values.plain(gives, [row]) == True{} : Bool}
        & Hold(gives, row, cells) & All(gives, rows, coming)
    case _ _:
      Empty
