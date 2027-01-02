# What goes to SQLite and what comes back, decided without it: a query that is
# declared right, its parameters as a text, and texts as rows.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./reply.bend as R
import 0x0dcd635e47a96b010e60ca265118e226/src/shape.bend as S
import 0x0dcd635e47a96b010e60ca265118e226/src/check.bend as Check
import 0x0dcd635e47a96b010e60ca265118e226/src/flat.bend as Flat
import ./text.bend as Text
import ./query.bend as Q

# --- parameters ---

# what is wrong with a query of this text
def trouble(  # noqa: L001 by Q.trouble, which has laws
  asks: S.Shape,
  gives: S.Shape,
  +txt: String
) -> Maybe<&2, String>:
  Q.trouble(asks, gives, Text.used(Text.cut(txt)), Text.closed(txt, False{}))

# the parameters of a query in JSON, when it asks for any
def args(+asks: S.Shape, value: S.Of(asks)) -> Maybe<&2, String>:  # noqa: L001 prints Flat.json, which has laws
  match asks value:
    case S.End{} _:
      None{}
    case +asks value:
      Some{Json.print(Flat.json(asks, value))}

# --- rows ---

# a column of a row: a text, null, or something else
type Cell is Data:
  Has{txt: String}
  Null{}
  Other{}

# what is there in place of a text, by SQLite's number for its kind
def instead(kind: Result<&1, &1, U32 & String, U32>) -> Cell:  # noqa: L001 SQLite's numbers: tested (tests/values.bend)
  match kind:
    case Done{5}:
      Null{}
    case _:
      Other{}

# the JSON that a column says, by how it is kept, if it says any
def said(kept: Q.Kept, cell: Cell) -> Maybe<&2, Value.Json>:
  match kept cell:
    case _ Null{}:
      Some{Json.null()}
    case _ Other{}:
      None{}
    case Q.Txt{} Has{txt}:
      Some{Json.str(txt)}
    case _ Has{txt}:
      Json.parse(txt)

# what a column says, read as its field. A table has no way to leave a column
# out, so NULL is how a row leaves out a field that may be: it is read as an
# optional one is
def column(
  +presence: S.Presence,
  +of: S.Shape,
  +way: List<&2, Value.Json>,
  value: Value.Json
) -> Check.Read<S.Held(presence, S.Of(of))>:
  match presence:
    case S.Omittable{}:
      Check.field(S.Optional{}, of, way, Some{value}, Json.null())
    case S.Needed{}:
      Check.field(S.Needed{}, of, way, Some{value}, Json.null())
    case S.Optional{}:
      Check.field(S.Optional{}, of, way, Some{value}, Json.null())
    case S.Or{+other}:
      Check.field(S.Or{other}, of, way, Some{value}, Json.null())

def field.on(
  +presence: S.Presence,
  +of: S.Shape,
  +way: List<&2, Value.Json>,
  value: Maybe<&2, Value.Json>
) -> Check.Read<S.Held(presence, S.Of(of))>:
  match value:
    case None{}:
      Check.refuse(S.Held(presence, S.Of(of)), "string_type",
        "a text, not a number or a blob", Check.At{way, Json.null()})
    case Some{value}:
      column(presence, of, way, value)

# a field, by its column
def field(
  +presence: S.Presence,
  +of: S.Shape,
  name: String,
  cell: Cell
) -> Check.Read<S.Held(presence, S.Of(of))>:
  field.on(presence, of, [Json.str(name)], said(Q.kept(of), cell))

# a record, by its columns in order
def record(+gives: S.Shape, cells: List<&2, Cell>) -> Check.Read<S.Of(gives)>:
  match gives cells:
    case S.Named{_, +of} cells:
      record(of, cells)
    case S.Strict{+of} cells:
      record(of, cells)
    case S.Row{name, _, +presence, +of, +rest} Con{cell, more}:
      Check.both(S.Held(presence, S.Of(of)), S.Of(rest),
        field(presence, of, name, cell), record(rest, more))
    case S.End{} _:
      Check.Good{Unit{}}
    case _ _:
      Check.Wrong{Nil{}}

# with one more row before the others: the rest of them, or why it is none
def with(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  -A: Data,
  seen: List<&2, A>,
  rest: List<&2, A> -> M(R.Reply(List<&2, A>)),
  row: Check.Read<A>
) -> M(R.Reply(List<&2, A>)):
  match row:
    case Check.Good{row}:
      rest(row <> seen)
    case Check.Wrong{errors}:
      pure(R.Reply(List<&2, A>), Fail{R.Refusal{R.Other{},
        "a row is not as declared: " ++ Json.print(Json.arr(errors))}})

def rows.on(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~cells: U32 -> Nat -> M(List<&2, Cell>),
  +gives: S.Shape,
  statement: U32,
  seen: List<&2, S.Of(gives)>,
  rest: List<&2, S.Of(gives)> -> M(R.Reply(List<&2, S.Of(gives)>)),
  more: R.Reply(Bool)
) -> M(R.Reply(List<&2, S.Of(gives)>)):
  match more:
    case Done{True{}}:
      bind(List<&2, Cell>, R.Reply(List<&2, S.Of(gives)>),
        cells(statement, List.length(&2, String, Q.names(gives))),
        cells => with(~M, ~pure, S.Of(gives), seen, rest, record(gives, cells)))
    case Done{False{}}:
      pure(R.Reply(List<&2, S.Of(gives)>),
        Done{List.reverse(&2, S.Of(gives), seen)})
    case Fail{refusal}:
      pure(R.Reply(List<&2, S.Of(gives)>), Fail{refusal})

# the rows of a statement, `most` at most, after those that were seen. The
# world it runs in is an argument, as in src/step.bend: `next` goes to the next
# row, if there is one more, and `cells` takes its columns
def rows(
  ~M: @-A: Type -> Type,
  ~pure: @-A: Type -> A -> M(A),
  ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B),
  ~next: U32 -> M(R.Reply(Bool)),
  ~cells: U32 -> Nat -> M(List<&2, Cell>),
  most: Nat,
  +gives: S.Shape,
  +statement: U32,
  seen: List<&2, S.Of(gives)>
) -> M(R.Reply(List<&2, S.Of(gives)>)):
  match most:
    case 0n:
      pure(R.Reply(List<&2, S.Of(gives)>),
        Done{List.reverse(&2, S.Of(gives), seen)})
    case 1n+most:
      bind(R.Reply(Bool), R.Reply(List<&2, S.Of(gives)>), next(statement),
        more => rows.on(~M, ~pure, ~bind, ~cells, gives, statement, seen,
          seen => rows(~M, ~pure, ~bind, ~next, ~cells, most, gives, statement,
            seen), more))

# --- errors ---

# whether SQLite's error is that another connection has the lock
def is_busy(+code: U32) -> Bool:  # noqa: L001 SQLite's numbers: tested (tests/values.bend)
  Bool.or(U32.is_eq(U32.and(code, 255), 5), U32.is_eq(U32.and(code, 255), 6))

# why, by SQLite's primary number of an error: BUSY, LOCKED, READONLY, IOERR,
# CORRUPT, FULL, CONSTRAINT and NOTADB
def reason.of(+primary: U32, code: U32) -> R.Reason:
  Bool.pick(R.Reason, U32.is_eq(primary, 5), R.Busy{},
    Bool.pick(R.Reason, U32.is_eq(primary, 6), R.Busy{},
      Bool.pick(R.Reason, U32.is_eq(primary, 8), R.ReadOnly{},
        Bool.pick(R.Reason, U32.is_eq(primary, 10), R.Io{},
          Bool.pick(R.Reason, U32.is_eq(primary, 11), R.Corrupt{},
            Bool.pick(R.Reason, U32.is_eq(primary, 13), R.Full{},
              Bool.pick(R.Reason, U32.is_eq(primary, 19), R.Broken{code},
                Bool.pick(R.Reason, U32.is_eq(primary, 26), R.Corrupt{},
                  R.Other{}))))))))

# why, by the number of SQLite's error: an extended one says more in its upper
# bytes, and its primary number is the lowest
def reason(+code: U32) -> R.Reason:
  reason.of(U32.and(code, 255), code)

# an error of SQLite's, told
def refused(  # noqa: L001 SQLite's numbers: tested (tests/values.bend)
  -A: Data,
  code: U32,
  says: String
) -> R.Reply(A):
  Fail{R.Refusal{reason(code), "database: " ++ says}}

# whether a SQLite 3 will do, by the number after its 3: from 3.45 on a float
# comes out of JSON as it was written
def new_enough(+minor: U32) -> R.Reply(Unit):  # noqa: L001 a comparison
  Bool.pick(R.Reply(Unit), U32.is_lt(minor, 45), Fail{R.Refusal{R.Other{},
    "SQLite 3." ++ U32.show(minor) ++ " was loaded, and 3.45 is the oldest"
      ++ " that will do"}}, Done{Unit{}})
