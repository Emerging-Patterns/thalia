# ezsqlite: typed SQLite for Bend 2, from queries declared once.
#
# A query says what it asks for, what a row of it gives and its SQL. From that
# come the arguments it takes and the type of what comes back.
#
#   def note() -> Db.Shape():
#     Db.record([Db.field("id", Db.whole()), Db.field("text", Db.text()),
#       Db.field("done", Db.flag())])
#
#   def by_done() -> Db.Query():
#     Db.select([Db.field("done", Db.flag())], note(),
#       "SELECT * FROM notes WHERE done = :done ORDER BY id")
#
#   Db.read(List<&2, Db.Of(note())>, db, conn =>
#     Db.all(by_done(), conn)("done", False{}))   # IO(Db.Reply(List<..>))
#
# A parameter that is missing, misspelt or of another type doesn't compile. A
# step (`read`, `write`, `read_slow`) is one transaction: all of it is kept, or nothing when
# it refuses. Writing steps take turns on one connection, reading ones have two
# more beside it, in WAL; `read_slow` marks one that leaves a reader to the
# others. This file is the whole public interface.
#
# Proven (laws/): a query that compiles has a parameter for every `:name` and
# no other; each goes by its name; rows read back as the values they were; a
# step is kept whole or not at all, and waits for a busy database; a change in a
# reading step is refused before SQLite hears of it; only a database in WAL has
# readers, and fewer marked slow steps run at once than there are readers, when
# there are two or more; a reading step holds no reader while it waits for the
# WAL to be emptied, and one that waited out an emptying keeps the turn it asks
# for next; upgrades run once and in order.
#
# Trusted, not proved: SQLite, from 3.45 on for floats in JSON, does what it
# says of BEGIN IMMEDIATE, COMMIT, ROLLBACK, `user_version` and JSON; the order
# of a query's rows stays when they are read out of it; the binding in sqlite/
# (bend-kit-sqlite, with a change: sqlite/CHANGES.md) hands texts on as they
# are; ezjson and ezschema by their own laws. This file is not in the laws, as
# it does the talking to SQLite: tests/ run it on real files.
#
# Also trusted: that what a reader of SQLite's reads in WAL is what was committed
# when its transaction began, so a step that begins after a write is answered
# sees it; and that the native runtime names the computation that runs a step
# (src/held.c), which refuses a step inside a step; `open` refuses when it
# doesn't.
#
# Also trusted: that the file SQLite hands out as its journal in WAL is the WAL,
# whose size says when it is emptied.
#
# Also trusted, in C (sqlite/effs/sqlite.c): a step of SQLite's that is likely
# to be long runs off Bend's event loop, on a helper thread, so the program's
# other work goes on. That rests on `io_work`, which Bend's runtime does not
# document, on the helper touching nothing of Bend's, and on a statement being
# out of reach of every effect while it runs. A step has its connection to
# itself, so no query waits on SQLite for another's on the loop. That holds for
# a `Conn` used only inside its step: don't keep one, and don't fork queries on
# one.
#
# Not here: blobs (JSON has none; a query for one is refused).
import Base
import ./sqlite/sqlite.bend as Sql
import 0x0dcd635e47a96b010e60ca265118e226/main.bend as E
import 0x0dcd635e47a96b010e60ca265118e226/src/shape.bend as S
import 0x0dcd635e47a96b010e60ca265118e226/src/number.bend as N
import ./src/reply.bend as R
import ./src/text.bend as Text
import ./src/query.bend as Q
import ./src/at.bend as At
import ./src/rows.bend as Rows
import ./src/step.bend as Step
import ./src/turn.bend as Turn
import ./src/upgrade.bend as Upgrade
import ./src/pool.bend as Pool
import ./src/held.bend as Held

# --- a record: a row, or parameters ---

# what a value may be
def Shape() -> Data:  # noqa: L001 ezschema's
  E.Shape()

# the type of a shape's values: `Db.Of(note())`
def Of(shape: S.Shape) -> Data:  # noqa: L001 ezschema's
  E.Of(shape)

# a text
def text() -> S.Shape:  # noqa: L001 ezschema's
  E.text()

# a text of `low` to `high` characters: `Db.text.between(1, 200)`
def text.between(low: U32, high: U32) -> S.Shape:
  E.text.between(low, high)

# a text that is an RFC 3339 date-time, `2026-12-30T18:00:00Z`
def date_time() -> S.Shape:  # noqa: L001 ezschema's
  E.date_time()

# one of these texts
def one_of(names: List<&2, String>) -> S.Shape:  # noqa: L001 ezschema's
  E.one_of(names)

# a whole number, 0 to 4294967295
def whole() -> S.Shape:  # noqa: L001 ezschema's
  E.whole()

# a whole number from `low` to `high`
def between(low: U32, high: U32) -> S.Shape:  # noqa: L001 ezschema's
  E.between(low, high)

# a whole number below 0 too: 4294967295 at most either side
def integer() -> S.Shape:  # noqa: L001 ezschema's
  E.integer()

# a whole number from `low` to `high`:
# `Db.integer.between(Db.minus(10), Db.plus(10))`
def integer.between(low: N.Int, high: N.Int) -> S.Shape:
  E.integer.between(low, high)

# a number, by its decimal digits
def decimal() -> S.Shape:  # noqa: L001 ezschema's
  E.decimal()

# true or false
def flag() -> S.Shape:  # noqa: L001 ezschema's
  E.flag()

# a list of these
def list(of: S.Shape) -> S.Shape:  # noqa: L001 ezschema's
  E.list(of)

# one of these, or null
def nullable(of: S.Shape) -> S.Shape:  # noqa: L001 ezschema's
  E.nullable(of)

# a shape with a name, for its JSON schema
def named(name: String, of: S.Shape) -> S.Shape:  # noqa: L001 ezschema's
  E.named(name, of)

# an object whose names are not known beforehand, with values of one shape
def map(of: S.Shape) -> S.Shape:  # noqa: L001 ezschema's
  E.map(of)

# an object of any members
def object() -> S.Shape:  # noqa: L001 ezschema's
  E.object()

# any value at all
def any() -> S.Shape:  # noqa: L001 ezschema's
  E.any()

# an object with these fields
def record(fields: List<&2, S.Field>) -> S.Shape:  # noqa: L001 ezschema's
  E.record(fields)

# an object with these fields and no other, wherever it stands
def record.strict(fields: List<&2, S.Field>) -> S.Shape:
  E.record.strict(fields)

# --- fields ---

# a field of a record: a column, or a parameter
def Field() -> Data:  # noqa: L001 ezschema's
  E.Field()

# a field that has to be there; `says` is told of it in the JSON schema
def needed(name: String, says: String, shape: S.Shape) -> S.Field:  # noqa: L001 ezschema's
  E.needed(name, says, shape)

# a field whose name says it all
def field(name: String, shape: S.Shape) -> S.Field:  # noqa: L001 ezschema's
  E.field(name, shape)

# a field that may be missing or NULL, a Maybe
def optional(name: String, says: String, shape: S.Shape) -> S.Field:  # noqa: L001 ezschema's
  E.optional(name, says, shape)

# a field that may be left out, a Maybe, NULL in its column as in an optional one
def omittable(name: String, says: String, shape: S.Shape) -> S.Field:  # noqa: L001 ezschema's
  E.omittable(name, says, shape)

# a field that `value` stands in for when it is missing
def or(  # noqa: L001 ezschema's
  name: String,
  says: String,
  +shape: S.Shape,
  value: S.Of(shape)
) -> S.Field:
  E.or(name, says, shape, value)

# --- values ---

# the value of a record, each field after its name and in the order they are
# declared: `Db.make(note())("id", 1, "text", "hi", "done", False{})`. Another
# name, one too many or too few, or a value of another type doesn't compile
def make(+shape: S.Shape) -> S.Makes(shape, S.Of(shape)):  # noqa: L001 ezschema's
  E.make(shape)

# a value in JSON: a row, to look at or to send
def print(shape: S.Shape, value: S.Of(shape)) -> String:  # noqa: L001 ezschema's
  E.print(shape, value)

# a number by its decimal digits
def Decimal() -> Data:  # noqa: L001 ezschema's
  E.Decimal()

# the number with these digits: `Db.digits("12.40")`
def digits(txt: String) -> S.Decimal:  # noqa: L001 ezschema's
  E.digits(txt)

# a number's digits
def digits.of(number: S.Decimal) -> String:
  E.digits.of(number)

# a whole number that may be below 0
def Int() -> Data:  # noqa: L001 ezschema's
  E.Int()

# this far above 0
def plus(size: U32) -> N.Int:  # noqa: L001 ezschema's
  E.plus(size)

# this far below 0
def minus(size: U32) -> N.Int:  # noqa: L001 ezschema's
  E.minus(size)

# how far a whole number is from 0
def size(number: N.Int) -> U32:  # noqa: L001 ezschema's
  E.size(number)

# whether a whole number is below 0
def is_below(number: N.Int) -> Bool:  # noqa: L001 ezschema's
  E.is_below(number)

# whether the first whole number is less than the second
def is_less(one: N.Int, two: N.Int) -> Bool:  # noqa: L001 ezschema's
  E.is_less(one, two)

# --- what is answered ---

# why there is no answer
def Refusal() -> Data:  # noqa: L001 re-export of the type R.Refusal
  R.Refusal

# `Done{value}`, or `Fail{refusal}`
def Reply(-A: Data) -> Data:  # noqa: L001 re-export of the type R.Reply
  R.Reply(A)

# a step's own refusal, with its reason
def refuse(-A: Data, why: String) -> Reply(A):  # noqa: L001 re-export of R.refuse
  R.refuse(A, why)

# a step that says no with a status, a place (`[]` for none) and a message, all
# of which the client is told by `answer`. Nothing the step wrote is kept
def stop(  # noqa: L001 re-export of R.stop
  -A: Data,
  status: U32,
  at: List<&2, String>,
  msg: String
) -> IO(Reply(A)):
  R.stop(A, status, at, msg)

# what a step answered, as what a client is answered: `ok(value)`, or
# `no(status, at, msg)`. A `stop` gives its own three. Anything else, a `refuse`
# too, has its `why` given to `log` and gives `status(refusal)`, `[]` and "the
# database refused"
def answer(  # noqa: L001 re-export of R.answer
  -A: Data,
  -R: Data,
  step: IO(Reply(A)),
  log: String -> IO(Unit),
  ok: A -> R,
  no: U32 -> List<&2, String> -> String -> R
) -> IO(R):
  R.answer(A, R, step, log, ok, no)

# what a refusal says to people
def why(refusal: R.Refusal) -> String:  # noqa: L001 re-export of R.why
  R.why(refusal)

# whether other programs kept the database busy
def is_busy(refusal: R.Refusal) -> Bool:  # noqa: L001 re-export of R.is_busy
  R.is_busy(refusal)

# whether a constraint would have been broken
def is_constraint(refusal: R.Refusal) -> Bool:  # noqa: L001 re-export of R.is_constraint
  R.is_constraint(refusal)

# `step`, with a UNIQUE, PRIMARY KEY or rowid that it breaks told as `stop`
# does: a status, a place and a message for the client. Any other refusal is
# left as it is, and nothing the step wrote is kept either way
def on_unique(  # noqa: L001 re-export of R.on_unique
  -A: Data,
  step: IO(Reply(A)),
  status: U32,
  at: List<&2, String>,
  msg: String
) -> IO(Reply(A)):
  R.on_unique(A, step, status, at, msg)

# the same for a foreign key. A deferred one fails at COMMIT, so give it the
# whole `write`, not a query in it
def on_foreign(  # noqa: L001 re-export of R.on_foreign
  -A: Data,
  step: IO(Reply(A)),
  status: U32,
  at: List<&2, String>,
  msg: String
) -> IO(Reply(A)):
  R.on_foreign(A, step, status, at, msg)

# whether a step refused by itself (`refuse`, `stop`)
def is_own(refusal: R.Refusal) -> Bool:  # noqa: L001 re-export of R.is_own
  R.is_own(refusal)

# whether there was no room for what was written
def is_full(refusal: R.Refusal) -> Bool:  # noqa: L001 re-export of R.is_full
  R.is_full(refusal)

# whether the database can't be written to
def is_readonly(refusal: R.Refusal) -> Bool:  # noqa: L001 re-export of R.is_readonly
  R.is_readonly(refusal)

# whether reading or writing its files failed
def is_io(refusal: R.Refusal) -> Bool:  # noqa: L001 re-export of R.is_io
  R.is_io(refusal)

# whether the file is damaged or no database
def is_corrupt(refusal: R.Refusal) -> Bool:  # noqa: L001 re-export of R.is_corrupt
  R.is_corrupt(refusal)

# whether the database has been closed
def is_closed(refusal: R.Refusal) -> Bool:  # noqa: L001 re-export of R.is_closed
  R.is_closed(refusal)

# the status a server answers a refusal with: a `stop`'s own, 503 for busy,
# full, read-only or closed, 500 else
def status(refusal: R.Refusal) -> U32:  # noqa: L001 re-export of R.status
  R.status(refusal)

# a query and what follows it, unless it was refused
def then(  # noqa: L001 re-export of R.then
  -A: Data,
  -B: Data,
  act: IO(Reply(A)),
  go: A -> IO(Reply(B))
) -> IO(Reply(B)):
  R.then(A, B, act, go)

# an answer read on
def reading(  # noqa: L001 re-export of R.reading
  -A: Data,
  -B: Data,
  act: IO(Reply(A)),
  read: A -> Reply(B)
) -> IO(Reply(B)):
  R.reading(A, B, act, read)

# --- declaring a query ---

# a query, once it is declared
def Query() -> Data:  # noqa: L001 re-export of the type Q.Query
  Q.Query

# nothing is of this type: the compiler shows it, with the reason, for what is
# not declared right
type QueryDeclaredWrong<-why: String> is Data:  # noqa: L001 only the compiler shows it
  QueryDeclaredWrong{}

# an `A`, when there is no trouble with it
def Fits(A: Data, trouble: Maybe<&2, String>) -> Data:  # noqa: L001 a type by Q.trouble, which has laws
  match trouble:
    case None{}:
      A
    case Some{why}:
      QueryDeclaredWrong<why>

# a value of that type
def fits(-A: Data, trouble: Maybe<&2, String>, value: A) -> Fits(A, trouble):  # noqa: L001 by Q.trouble, which has laws
  match trouble:
    case None{}:
      value
    case Some{_}:
      QueryDeclaredWrong{}

# a query, when it is declared right
def Declared(asks: S.Shape, gives: S.Shape, txt: String) -> Data:  # noqa: L001 a type by Q.trouble, which has laws
  Fits(Q.Query, Rows.trouble(asks, gives, txt))

# a query of these records and this text
def declared(  # noqa: L001 by Q.trouble, which has laws
  does: Q.Does,
  +asks: S.Shape,
  +gives: S.Shape,
  +txt: String
) -> Declared(asks, gives, txt):
  +cut = Text.cut(txt)
  fits(Q.Query,
    Q.trouble(asks, gives, Text.used(cut), Text.closed(txt, False{})),
    Q.Query{does, asks, gives, cut})

# a query that reads: any SELECT whose columns are named as `gives` says
def select(  # noqa: L001 by Q.trouble, which has laws
  asks: List<&2, S.Field>,
  gives: S.Shape,
  txt: String
) -> Declared(S.record(asks), gives, txt):
  declared(Q.Reads{}, S.record(asks), gives, txt)

# one that changes: an INSERT, UPDATE or DELETE without RETURNING. It gives
# these columns of each row it changed
def change(  # noqa: L001 by Q.trouble, which has laws
  asks: List<&2, S.Field>,
  gives: S.Shape,
  txt: String
) -> Declared(S.record(asks), gives, txt):
  declared(Q.Changes{}, S.record(asks), gives, txt)

# the insert of a record into a table; `tail` may say what is done about a row
# that is there already (`ON CONFLICT ..`)
def insert(  # noqa: L001 by Q.trouble, which has laws
  table: String,
  +row: S.Shape,
  gives: S.Shape,
  tail: String
) -> Declared(row, gives, Q.insert(table, Q.names(row), tail)):
  declared(Q.Changes{}, row, gives, Q.insert(table, Q.names(row), tail))

# a list of records as the one parameter `rows`
def rows_of(row: S.Shape) -> S.Shape:  # noqa: L001 the S.Row constructor
  S.Row{"rows", "", S.Needed{}, S.Many{row}, S.End{}}

# the insert of a list of records, `rows`, in one statement
def insert_all(  # noqa: L001 by Q.trouble, which has laws
  table: String,
  +row: S.Shape,
  tail: String
) -> Declared(rows_of(row), S.End{}, Q.insert_all(table, row, tail)):
  declared(Q.Changes{}, rows_of(row), S.End{}, Q.insert_all(table, row, tail))

# a record of these fields of another: what of a table's row a query is about.
# A name that the record lacks doesn't compile
def only(  # noqa: L001 a wrong name doesn't compile (tests/uncompiled.sh)
  +shape: S.Shape,
  +names: List<&2, String>
) -> Fits(S.Shape, Q.lacks(names, Q.names(shape), "the record has no ", "")):
  fits(S.Shape, Q.lacks(names, Q.names(shape), "the record has no ", ""),
    S.record(Q.fields(shape, names)))

# a field of a row: `Db.at(note(), "text", row)`. A name that the record lacks
# doesn't compile
def at(  # noqa: L001 a wrong name doesn't compile (tests/uncompiled.sh)
  +shape: S.Shape,
  +name: String,
  value: S.Of(shape)
) -> At.At(shape, name):
  At.at(shape, name, value)

# no columns
def nothing() -> S.Shape:  # noqa: L001 the S.End constructor
  S.End{}

# --- a connection ---

# a database that is open: the connection that writes, the channel its turn is
# had from, the one a reading step's connection is had from, how many readers
# there are (none: it is the writer's channel), the size of WAL at which it is
# emptied next, the gate that those who wait out an emptying go through, the
# mark that is there while one goes on, and the turns of the steps that are
# marked as slow
type Db is Data:  # noqa: L001 holds handles and channels (trusted above)
  Db{handle: U32, writing: Chan(U32), reading: Chan(U32), readers: U32, tries: Nat,
    due: Chan(U32), gate: Chan(Unit), mark: Chan(Unit), slow: Chan(Unit)}

# a connection, which only a step has, and whether its step writes
type Conn is Data:  # noqa: L001 holds a handle (trusted above)
  Conn{handle: U32, writes: Bool}

# what an effect of SQLite's answers: its value, or a code and a message
def Res(-A: Type) -> Type:  # noqa: L001 what the binding's effects answer
  Result<&1, &1, U32 & String, A>

# what an effect of SQLite's gives the next one
def after.on(
  -A: Type,
  -B: Data,
  got: Res(A),
  go: A -> IO(Reply(B))
) -> IO(Reply(B)):
  match got:
    case Fail{(code, says)}:
      IO.pure(Reply(B), Rows.refused(B, code, says))
    case Done{value}:
      go(value)

# an effect of SQLite's and what follows it, unless it failed
def after(  # noqa: L001 talks to SQLite (trusted above)
  -A: Type,
  -B: Data,
  act: IO(Res(A)),
  go: A -> IO(Reply(B))
) -> IO(Reply(B)):
  IO.bind(Res(A), Reply(B), act, got => after.on(A, B, got, go))

def cell.on(got: Res(String), +statement: U32, +index: U32) -> IO(Rows.Cell):
  match got:
    case Done{txt}:
      IO.pure(Rows.Cell, Rows.Has{txt})
    case Fail{_}:
      IO.bind(Res(U32), Rows.Cell, Sql.stmt.column.kind(statement, index),
        kind => IO.pure(Rows.Cell, Rows.instead(kind)))

# a column of a statement's row: its text, or what is there in place of one
def cell(+statement: U32, +index: U32) -> IO(Rows.Cell):  # noqa: L001 talks to SQLite (trusted above)
  IO.bind(Res(String), Rows.Cell, Sql.stmt.column.text(statement, index),
    got => cell.on(got, statement, index))

# the first columns of a statement's row
def cells(  # noqa: L001 talks to SQLite (trusted above)
  count: Nat,
  +statement: U32,
  +index: U32
) -> IO(List<&2, Rows.Cell>):
  match count:
    case 0n:
      IO.pure(List<&2, Rows.Cell>, Nil{})
    case 1n+count:
      do IO<List<&2, Rows.Cell>>:
        one : Rows.Cell <- cell(statement, index)
        more : List<&2, Rows.Cell> <- cells(count, statement, U32.inc(index))
        return one <> more

# whether a statement has one more row, on which it is then
def next(statement: U32) -> IO(Reply(Bool)):  # noqa: L001 talks to SQLite (trusted above)
  after(Bool, Bool, Sql.stmt.step(statement),
    more => IO.pure(Reply(Bool), Done{more}))

# the parameters, if there are any, all in one text
def bound(+statement: U32, args: Maybe<&2, String>) -> IO(Res(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  match args:
    case None{}:
      IO.pure(Res(Unit), Done{Unit{}})
    case Some{args}:
      Sql.stmt.bind.text(statement, 1, args)

# a statement's answer, once it is closed. A statement's id gets no further
# than this: its last use is here, in its step, so when the binding's ids come
# round nothing holds an old one
def closing(  # noqa: L001 talks to SQLite (trusted above)
  -A: Data,
  statement: U32,
  act: IO(Reply(A))
) -> IO(Reply(A)):
  IO.bind(Reply(A), Reply(A), act, got =>
    IO.bind(Res(Unit), Reply(A), Sql.stmt.finalize(statement),
      _r => IO.pure(Reply(A), got)))

# a statement of this text: one that the connection keeps, when it is told so.
# What is said in every step and what a query asks is kept. A PRAGMA that sets
# something does it while it is prepared, so that one is never
def prepared(keeps: Bool, handle: U32, sql: String) -> IO(Res(U32)):  # noqa: L001 talks to SQLite (trusted above)
  match keeps:
    case True{}:
      Sql.stmt.prepare.kept(handle, sql)
    case False{}:
      Sql.stmt.prepare(handle, sql)

# what `go` takes of a statement's first row
def once(  # noqa: L001 talks to SQLite (trusted above)
  -A: Data,
  keeps: Bool,
  handle: U32,
  sql: String,
  go: U32 -> IO(Reply(A))
) -> IO(Reply(A)):
  after(U32, A, prepared(keeps, handle, sql), +statement =>
    closing(A, statement, after(Bool, A, Sql.stmt.step(statement),
      _more => go(statement))))

# a statement that answers nothing
def act(handle: U32, sql: String) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  once(Unit, False{}, handle, sql, _s => IO.pure(Reply(Unit), Done{Unit{}}))

# the same, of a text that every step says
def said(handle: U32, sql: String) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  once(Unit, True{}, handle, sql, _s => IO.pure(Reply(Unit), Done{Unit{}}))

# the one number that a statement answers
def number(handle: U32, sql: String) -> IO(Reply(U32)):  # noqa: L001 talks to SQLite (trusted above)
  once(U32, False{}, handle, sql, statement =>
    after(U32, U32, Sql.stmt.column.int(statement, 0),
      number => IO.pure(Reply(U32), Done{number})))

# statements one after the other, until one is refused
def acts(statements: List<&2, String>, +handle: U32) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  match statements:
    case Nil{}:
      IO.pure(Reply(Unit), Done{Unit{}})
    case Con{statement, more}:
      then(Unit, Unit, act(handle, statement), _u => acts(more, handle))

# what SQLite does by itself after some errors (a full disk, a trigger's
# RAISE(ROLLBACK)): it ends the transaction. The step may go on after a refusal,
# and what it wrote then would be kept though it refuses in the end. BEGIN is an
# error in a transaction; where it is none, nothing more can be written until
# the step is over (`ended`), and its COMMIT fails, unless the step's own SQL
# begins another transaction: nothing is written in that one either
def asked(-A: Data, handle: U32, got: Reply(A)) -> IO(Reply(A)):  # noqa: L001 talks to SQLite (trusted above)
  match got:
    case Done{value}:
      IO.pure(Reply(A), Done{value})
    case Fail{refusal}:
      IO.bind(Reply(Unit), Reply(A),
        acts(["BEGIN", "PRAGMA query_only = ON", "ROLLBACK"], handle),
        _r => IO.pure(Reply(A), Fail{refusal}))

# at most this many rows of a statement, in a step
def ask(  # noqa: L001 talks to SQLite (trusted above)
  +handle: U32,
  sql: String,
  args: Maybe<&2, String>,
  +gives: S.Shape,
  most: Nat
) -> IO(Reply(List<&2, S.Of(gives)>)):
  IO.bind(Reply(List<&2, S.Of(gives)>), Reply(List<&2, S.Of(gives)>),
    after(U32, List<&2, S.Of(gives)>, Sql.stmt.prepare.kept(handle, sql),
      +statement => closing(List<&2, S.Of(gives)>, statement,
        after(Unit, List<&2, S.Of(gives)>, bound(statement, args),
          _u => Rows.rows(~IO, ~IO.pure, ~IO.bind,
            ~(statement => next(statement)),
            ~(statement => columns => cells(columns, statement, 0)), most,
            gives, statement, Nil{})))),
    got => asked(List<&2, S.Of(gives)>, handle, got))

# --- running a query ---

# a query's rows, `most` at most
def values(  # noqa: L001 talks to SQLite (trusted above)
  +query: Q.Query,
  most: Nat,
  conn: Conn,
  value: S.Of(Q.asks(query))
) -> IO(Reply(List<&2, S.Of(Q.gives(query))>)):
  Conn{handle, writes} = conn
  Pool.gated(List<&2, S.Of(Q.gives(query))>, writes, Q.does(query),
    ask(handle, Q.sql(query), Rows.args(Q.asks(query), value), Q.gives(query),
      most))

# every row: `Db.all(by_done(), conn)("done", False{})`
def all(  # noqa: L001 talks to SQLite (trusted above)
  +query: Q.Query,
  conn: Conn
) -> S.Makes(Q.asks(query), IO(Reply(List<&2, S.Of(Q.gives(query))>))):
  S.make.on(Q.asks(query), IO(Reply(List<&2, S.Of(Q.gives(query))>)),
    value => values(query, 4294967295n, conn, value))

# the first row, if there is one
def first(  # noqa: L001 talks to SQLite (trusted above)
  +query: Q.Query,
  conn: Conn
) -> S.Makes(Q.asks(query), IO(Reply(Maybe<&2, S.Of(Q.gives(query))>))):
  S.make.on(Q.asks(query), IO(Reply(Maybe<&2, S.Of(Q.gives(query))>)),
    value => reading(List<&2, S.Of(Q.gives(query))>,
      Maybe<&2, S.Of(Q.gives(query))>, values(query, 1n, conn, value),
      rows => Done{List.head(&2, S.Of(Q.gives(query)), rows)}))

# makes the changes, and answers how many rows they changed
def run(  # noqa: L001 talks to SQLite (trusted above)
  +query: Q.Query,
  conn: Conn
) -> S.Makes(Q.asks(query), IO(Reply(U32))):
  Conn{+handle, writes} = conn
  S.make.on(Q.asks(query), IO(Reply(U32)), value =>
    then(List<&2, S.Of(Q.gives(query))>, U32,
      values(query, 4294967295n, Conn{handle, writes}, value),
      _rows => number(handle, "SELECT changes()")))

# --- steps ---

# a transaction that has not begun is over
def begun(handle: U32, got: Reply(Unit)) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  match got:
    case Done{_}:
      IO.pure(Reply(Unit), Done{Unit{}})
    case Fail{refusal}:
      IO.bind(Reply(Unit), Reply(Unit), act(handle, "ROLLBACK"),
        _r => IO.pure(Reply(Unit), Fail{refusal}))

# turns it on or off
def switched(on: Bool, handle: U32) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  match on:
    case True{}:
      act(handle, "PRAGMA query_only = ON")
    case False{}:
      act(handle, "PRAGMA query_only = OFF")

# `got`, once `query_only` is as the connection is to have it
def left(  # noqa: L001 talks to SQLite (trusted above)
  wrong: Bool,
  keeps: Bool,
  handle: U32,
  got: Reply(Unit)
) -> IO(Reply(Unit)):
  match wrong:
    case True{}:
      IO.bind(Reply(Unit), Reply(Unit), switched(keeps, handle),
        _r => IO.pure(Reply(Unit), got))
    case False{}:
      IO.pure(Reply(Unit), got)

# the same, by what SQLite said of it; set when it didn't say
def said.locked(
  was: Reply(U32),
  +keeps: Bool,
  handle: U32,
  got: Reply(Unit)
) -> IO(Reply(Unit)):
  match was:
    case Done{on}:
      left(Bool.xor(U32.is_ne(on, 0), keeps), keeps, handle, got)
    case Fail{_}:
      left(True{}, keeps, handle, got)

# ends a step: COMMIT or ROLLBACK, and then the connection is as it was: a
# reader refuses writes (`reader`) and the writer takes them. `asked` turns
# `query_only` on, and a step's own SQL may turn it either way (a BEGIN after
# SQLite ended the transaction has either ending succeed), so it is read after
# both. Setting it has SQLite prepare every kept statement again, so it is only
# set when it is wrong
def ended(+reader: Bool, +handle: U32, sql: String) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  IO.bind(Reply(Unit), Reply(Unit), said(handle, sql), got =>
    IO.bind(Reply(U32), Reply(Unit), number(handle, "PRAGMA query_only"),
      was => said.locked(was, reader, handle, got)))

# says one thing to SQLite around a step
def say(  # noqa: L001 talks to SQLite (trusted above)
  +reader: Bool,
  +handle: U32,
  saying: Step.Saying
) -> IO(Reply(Unit)):
  match saying:
    case Step.Begin{True{}}:
      said(handle, "BEGIN IMMEDIATE")
    case Step.Begin{False{}}:
      IO.bind(Reply(Unit), Reply(Unit),
        then(Unit, Unit, said(handle, "BEGIN"),
          _u => said(handle, "PRAGMA schema_version")),
        got => begun(handle, got))
    case Step.Commit{}:
      ended(reader, handle, "COMMIT")
    case Step.Rollback{}:
      ended(reader, handle, "ROLLBACK")

# the program's other work goes on meanwhile
def wait() -> IO(Unit):  # noqa: L001 a sleep
  IO.sleep(10)

# a step on a connection that is its own meanwhile, in a transaction
def within(  # noqa: L001 talks to SQLite (trusted above)
  -A: Data,
  reader: Bool,
  tries: Nat,
  +handle: U32,
  +writes: Bool,
  act: Conn -> IO(Reply(A))
) -> IO(Reply(A)):
  match reader:
    case True{}:
      Step.within(~IO, ~IO.pure, ~IO.bind,
        ~(handle => saying => say(True{}, handle, saying)), ~wait(), A, tries,
        handle, writes, act(Conn{handle, writes}))
    case False{}:
      Step.within(~IO, ~IO.pure, ~IO.bind,
        ~(handle => saying => say(False{}, handle, saying)), ~wait(), A, tries,
        handle, writes, act(Conn{handle, writes}))

# what a step is told when its database is closed
def shut(-A: Data) -> IO(Reply(A)):  # noqa: L001 talks to SQLite (trusted above)
  IO.pure(Reply(A), Fail{R.Refusal{R.Closed{}, "the database is closed"}})

# --- the gate ---

# where a step's turn is had, and the gate and the emptying's mark beside it
type Door is Data:  # noqa: L001 holds channels (trusted above)
  Door{turns: Chan(U32), gate: Chan(Unit), mark: Chan(Unit)}

# the channel of the gate, or of the mark
def door.of(door: Door, slot: Turn.Slot) -> Chan(Unit):
  Door{_, gate, mark} = door
  match slot:
    case Turn.Gate{}:
      gate
    case Turn.Mark{}:
      mark

# puts its one value into one of them
def unshut(+chan: Chan(Unit)) -> IO(Unit):  # noqa: L001 a send
  IO.bind(Result<&1, &1, Unit, Unit>, Unit, Chan.send(Unit, chan, Unit{}),
    _s => IO.pure(Unit, Unit{}))

# whether its value was there, and so was taken
def door.seen(got: Poll<&1, &1, Maybe<&1, Unit>, Unit>) -> Bool:
  match got:
    case Ready{_}:
      True{}
    case Wait{_}:
      False{}

# takes it: once it is there when `waits`, and else only if it is there now
def door.have(door: Door, slot: Turn.Slot, waits: Bool) -> IO(Bool):
  match waits:
    case True{}:
      IO.bind(Maybe<&1, Unit>, Bool, Chan.recv(Unit, door.of(door, slot)),
        _v => IO.pure(Bool, True{}))
    case False{}:
      IO.bind(Poll<&1, &1, Maybe<&1, Unit>, Unit>, Bool,
        Chan.try_recv(Unit, door.of(door, slot), 0),
        got => IO.pure(Bool, door.seen(got)))

# puts it back
def door.put(door: Door, slot: Turn.Slot) -> IO(Unit):
  unshut(door.of(door, slot))

# goes through the gate, behind those who wait at it (src/turn.bend's
# `through`), each of whom lets in the next and goes on at once: a look is at
# the emptying's mark, so it doesn't matter who has the gate meanwhile.
# Trusted: Bend's event loop runs computations in the order that they were woken
# or put aside, each until it waits, for 64 effects at most. A step that finds
# the gate there was put aside since it looked, as the emptying has ended
# meanwhile, so it has the effects to ask for its turn before another runs, as
# one that was woken at the gate has. So `close`, which goes through behind
# them, asks for the readers' turns behind them too
def door.through(door: Door) -> IO(Unit):
  Turn.through(~IO, ~IO.bind, ~Door,
    ~(door => slot => waits => door.have(door, slot, waits)),
    ~(door => slot => door.put(door, slot)), door)

# an emptying's start: reading steps wait from now on
def door.shut(door: Door) -> IO(Unit):
  Turn.shut(~IO, ~IO.bind, ~Door,
    ~(door => slot => waits => door.have(door, slot, waits)),
    ~(door => slot => door.put(door, slot)), door)

# and its end
def door.reopen(door: Door) -> IO(Unit):
  Turn.reopen(~IO, ~IO.bind, ~Door,
    ~(door => slot => waits => door.have(door, slot, waits)),
    ~(door => slot => door.put(door, slot)), door)

# --- the WAL ---

# gives a channel its connections
def filled(handles: List<&2, U32>, +turns: Chan(U32)) -> IO(Unit):  # noqa: L001 talks to SQLite (trusted above)
  match handles:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{handle, more}:
      IO.bind(Result<&1, &1, U32, Unit>, Unit, Chan.send(U32, turns, handle),
        _s => filled(more, turns))

# `go` with this one too, if it was had
def gather.on(
  got: Poll<&1, &1, Maybe<&1, U32>, Unit>,
  had: List<&2, U32>,
  go: List<&2, U32> -> IO(List<&2, U32>)
) -> IO(List<&2, U32>):
  match got:
    case Ready{Some{handle}}:
      go(handle <> had)
    case _:
      IO.pure(List<&2, U32>, had)

# the readers had by `until`: each is taken once its step is over, so none
# begins meanwhile
def gathered(  # noqa: L001 talks to SQLite (trusted above)
  count: Nat,
  +turns: Chan(U32),
  +until: Nat,
  had: List<&2, U32>
) -> IO(List<&2, U32>):
  match count:
    case 0n:
      IO.pure(List<&2, U32>, had)
    case 1n+count:
      IO.bind(Nat, List<&2, U32>, IO.now(), now =>
        IO.bind(Poll<&1, &1, Maybe<&1, U32>, Unit>, List<&2, U32>,
          Chan.try_recv(U32, turns, U32.from_nat(Nat.max(Nat.sub(until, now), 1n))),
          got => gather.on(got, had, all => gathered(count, turns, until, all))))

# whether nothing was in the way
def was.free(got: Reply(U32)) -> Bool:
  match got:
    case Done{busy}:
      U32.is_eq(busy, 0)
    case Fail{_}:
      False{}

# the WAL copied into the file and cut to nothing, unless it is in use: the
# pragma's first number is 1 then
def emptied(all: Bool, handle: U32) -> IO(Bool):  # noqa: L001 talks to SQLite (trusted above)
  match all:
    case False{}:
      IO.pure(Bool, False{})
    case True{}:
      IO.bind(Reply(U32), Bool,
        number(handle, "PRAGMA wal_checkpoint(TRUNCATE)"),
        got => IO.pure(Bool, was.free(got)))

# keeps a channel's one value
def put(+chan: Chan(U32), value: U32) -> IO(Unit):  # noqa: L001 a send
  IO.bind(Result<&1, &1, U32, Unit>, Unit, Chan.send(U32, chan, value),
    _s => IO.pure(Unit, Unit{}))

# holds reading steps up until the WAL is empty, for `patience` ms at most (1 s
# if that is less), and then gives the writer its turn back
def trim(  # noqa: L001 talks to SQLite (trusted above)
  db: Db
) -> IO(Unit):
  Db{+handle, writing, +reading, +readers, tries, due, gate, mark, _} = db
  +door : Door = Door{reading, gate, mark}
  do IO<Unit>:
    door.shut(door)
    now : Nat <- IO.now()
    held : List<&2, U32> <- gathered(U32.to_nat(readers), reading,
      Nat.add(now, Nat.max(Nat.mul(tries, 10n), 1000n)), Nil{})
    +held : List<&2, U32> = held
    free : Bool <- emptied(
      Nat.is_eq(List.length(&2, U32, held), U32.to_nat(readers)), handle)
    filled(held, reading)
    door.reopen(door)
    size : U32 <- Sql.db.wal.size(handle)
    put(due, Pool.tried(free, size))
    put(writing, handle)

# the writer's turn is given back now, or once the WAL is empty
def settle.on(
  over: Bool,
  size: U32,
  next: U32,
  db: Db
) -> IO(Unit):
  match over:
    case True{}:
      IO.spawn(Unit, trim(db))
    case False{}:
      Db{handle, writing, _, _, _, due, _, _, _} = db
      IO.bind(Unit, Unit, put(due, Pool.calm(size, next)),
        _u => put(writing, handle))

# by when the next try was due
def settle(  # noqa: L001 talks to SQLite (trusted above)
  got: Maybe<&1, U32>,
  +size: U32,
  +db: Db
) -> IO(Unit):
  match got:
    case None{}:
      IO.pure(Unit, Unit{})
    case Some{+next}:
      settle.on(Pool.over(size, next), size, next, db)

# gives a step's connection back. A writer beside readers looks at the WAL first
def back(  # noqa: L001 talks to SQLite (trusted above)
  looks: Bool,
  +handle: U32,
  turns: Chan(U32),
  +db: Db
) -> IO(Unit):
  match looks:
    case False{}:
      put(turns, handle)
    case True{}:
      Db{_, _, _, _, _, due, _, _, _} = db
      IO.bind(U32, Unit, Sql.db.wal.size(handle), size =>
        IO.bind(Maybe<&1, U32>, Unit, Chan.recv(U32, due),
          got => settle(got, size, db)))

# --- a step's turn ---

# a step on the connection that the channel gave, given back after
def on(  # noqa: L001 talks to SQLite (trusted above)
  -A: Data,
  got: Maybe<&1, U32>,
  +db: Db,
  +writes: Bool,
  act: Conn -> IO(Reply(A))
) -> IO(Reply(A)):
  match got:
    case None{}:
      shut(A)
    case Some{+handle}:
      Db{_, +writing, +reading, +readers, +tries, _, _, _, _} = db
      +pooled : Bool = U32.is_lt(0, readers)
      do IO<Reply(A)>:
        answer : Reply(A) <- within(A, Bool.and(Bool.not(writes), pooled),
          tries, handle, writes, act)
        back(Bool.and(writes, pooled), handle,
          Pool.lane(Chan(U32), writes, writing, reading), db)
        return answer

# what a step inside a step of the same database is told
def nested(-A: Data) -> IO(Reply(A)):  # noqa: L001 talks to SQLite (trusted above)
  IO.pure(Reply(A), Fail{R.Refusal{R.Other{},
    "a step can't start inside a step of the same database"}})

# `go`, unless this computation is in a step of the database already
def entered(  # noqa: L001 talks to SQLite (trusted above)
  -A: Data,
  got: Bool,
  +handle: U32,
  go: IO(Reply(A))
) -> IO(Reply(A)):
  match got:
    case False{}:
      nested(A)
    case True{}:
      do IO<Reply(A)>:
        answer : Reply(A) <- go
        Held.leave(handle)
        return answer

# `go` with the database entered
def alone(  # noqa: L001 talks to SQLite (trusted above)
  -A: Data,
  +handle: U32,
  go: IO(Reply(A))
) -> IO(Reply(A)):
  IO.bind(Bool, Reply(A), Held.enter(handle),
    got => entered(A, got, handle, go))

# the database's handle
def held.by(db: Db) -> U32:
  Db{handle, _, _, _, _, _, _, _, _} = db
  handle

# a turn
def turn.had(door: Door) -> IO(Maybe<&1, U32>):
  Door{turns, _, _} = door
  Chan.recv(U32, turns)

# a turn given back
def turn.give(door: Door, conn: U32) -> IO(Unit):
  Door{turns, _, _} = door
  put(turns, conn)

# the channel a step waits at, whether it takes a reader, and the gate
def waited(  # noqa: L001 talks to SQLite (trusted above)
  db: Db,
  +writes: Bool
) -> IO(Maybe<&1, U32>):
  Db{_, writing, reading, readers, _, _, gate, mark, _} = db
  Turn.stepped(~IO, ~IO.pure, ~IO.bind, ~Door, ~(door => turn.had(door)),
    ~(door => slot => waits => door.have(door, slot, waits)),
    ~(door => slot => door.put(door, slot)),
    ~(door => conn => turn.give(door, conn)),
    Pool.rounds(Bool.and(Bool.not(writes), U32.is_lt(0, readers))),
    Door{Pool.lane(Chan(U32), writes, writing, reading), gate, mark})

# a step, on a writer or a reader as it writes or not
def step(  # noqa: L001 talks to SQLite (trusted above)
  -A: Data,
  +db: Db,
  +writes: Bool,
  act: Conn -> IO(Reply(A))
) -> IO(Reply(A)):
  alone(A, held.by(db), IO.bind(Maybe<&1, U32>, Reply(A), waited(db, writes),
    got => on(A, got, db, writes, act)))

# a step that changes the database: all of it is kept when it answers `Ok`,
# nothing when it refuses. It is alone: other programs wait for it to end
def write(  # noqa: L001 talks to SQLite (trusted above)
  -A: Data,
  db: Db,
  act: Conn -> IO(Reply(A))
) -> IO(Reply(A)):
  step(A, db, True{}, act)

# a step that reads: all it sees is of one moment, and nothing it does is kept
def read(-A: Data, db: Db, act: Conn -> IO(Reply(A))) -> IO(Reply(A)):  # noqa: L001 talks to SQLite (trusted above)
  step(A, db, False{}, act)

# --- slow steps ---

# puts that many turns for marked steps into their channel
def dealt(count: Nat, +turns: Chan(Unit)) -> IO(Unit):  # noqa: L001 sends
  match count:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+count:
      IO.bind(Unit, Unit, unshut(turns), _u => dealt(count, turns))

# the turns of marked steps beside this many readers, as many as Pool.slow says
def marks(readers: U32) -> IO(Chan(Unit)):  # noqa: L001 sends
  +many : Nat = Pool.slow(U32.to_nat(readers))
  do IO<Chan(Unit)>:
    +turns : Chan(Unit) <- Chan.new(Unit, U32.from_nat(many))
    dealt(many, turns)
    return turns

# `go` with a marked step's turn, waited for in the order of asking and given
# back after, whatever the step answered
def marked(  # noqa: L001 waits and gives back
  -A: Data,
  +turns: Chan(Unit),
  go: IO(Reply(A))
) -> IO(Reply(A)):
  do IO<Reply(A)>:
    _turn : Maybe<&1, Unit> <- Chan.recv(Unit, turns)
    answer : Reply(A) <- go
    unshut(turns)
    return answer

# the channel of those turns
def marks.of(db: Db) -> Chan(Unit):
  Db{_, _, _, _, _, _, _, _, slow} = db
  slow

# a reading step that is known to take long. It is `read`, but no more of them
# run at once than leave one reader to the others
def read_slow(  # noqa: L001 talks to SQLite (trusted above)
  -A: Data,
  +db: Db,
  act: Conn -> IO(Reply(A))
) -> IO(Reply(A)):
  alone(A, held.by(db), marked(A, marks.of(db),
    IO.bind(Maybe<&1, U32>, Reply(A), waited(db, False{}),
      got => on(A, got, db, False{}, act))))

# --- opening ---

def upgrade.on(todo: Upgrade.Todo, now: U32, handle: U32) -> IO(Reply(Unit)):
  match todo:
    case Upgrade.Newer{}:
      IO.pure(Reply(Unit), Fail{R.Refusal{R.Other{},
        "the database had more upgrades than this program knows"}})
    case Upgrade.Todo{statements}:
      acts(List.append(&2, String, statements,
        ["PRAGMA user_version = " ++ U32.show(now)]), handle)

# the upgrades that a database still needs, all or none
def upgrade(  # noqa: L001 talks to SQLite (trusted above)
  +upgrades: List<&2, List<&2, String>>,
  conn: Conn
) -> IO(Reply(Unit)):
  Conn{+handle, _} = conn
  then(U32, Unit, number(handle, "PRAGMA user_version"),
    had => upgrade.on(Upgrade.todo(U32.to_nat(had), upgrades),
      U32.from_nat(List.length(&2, List<&2, String>, upgrades)), handle))

# whether SQLite takes these queries: a name that the database lacks is told
def check(queries: List<&2, Q.Query>, +conn: Conn) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  match queries:
    case Nil{}:
      IO.pure(Reply(Unit), Done{Unit{}})
    case Con{+query, more}:
      Conn{+handle, writes} = conn
      after(U32, Unit, Sql.stmt.prepare(handle, Q.sql(query)), statement =>
        after(Unit, Unit, Sql.stmt.finalize(statement),
          _u => check(more, Conn{handle, writes})))

# what a database is told when it is opened. The wait for other programs is
# this module's own (`wait`), as SQLite's would hold up the whole program
def settings() -> List<&2, String>:  # noqa: L001 a list of texts
  ["PRAGMA busy_timeout = 0", "PRAGMA journal_mode = WAL",
    "PRAGMA foreign_keys = ON", "PRAGMA journal_size_limit = 67108864"]

# whether the SQLite that was loaded is new enough. Any SELECT looks at the
# file, so another program's lock is in its way too
def supported(handle: U32) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  reading(U32, Unit,
    number(handle, "SELECT CAST(substr(sqlite_version(), 3) AS INTEGER)"),
    minor => Rows.new_enough(minor))

# that it is, and then the settings
def settled(+handle: U32) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  then(Unit, Unit, supported(handle), _u => acts(settings(), handle))

# `again` when it was busy
def set.on(got: Reply(Unit), again: IO(Reply(Unit))) -> IO(Reply(Unit)):
  match got:
    case Fail{R.Refusal{R.Busy{}, _}}:
      again
    case got:
      IO.pure(Reply(Unit), got)

# tells it, again while other programs are at it. When some open a new file at
# once, all but one are told that it is locked, however long SQLite may wait
def set(tries: Nat, +handle: U32) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  match tries:
    case 0n:
      settled(handle)
    case 1n+tries:
      IO.bind(Reply(Unit), Reply(Unit), settled(handle), got =>
        set.on(got, IO.bind(Unit, Reply(Unit), wait(),
          _u => set(tries, handle))))

# closes connections, one after the other
def shut.each(handles: List<&2, U32>) -> IO(Unit):
  match handles:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{handle, more}:
      IO.bind(Res(Unit), Unit, Sql.db.close(handle),
        _c => shut.each(more))

# what a reader is told: it never changes anything
def reads_only() -> List<&2, String>:  # noqa: L001 a list of texts
  ["PRAGMA busy_timeout = 0", "PRAGMA query_only = ON"]

# a reader that could not be set is closed again
def reader.set(got: Reply(Unit), handle: U32) -> IO(Reply(U32)):
  match got:
    case Done{_}:
      IO.pure(Reply(U32), Done{handle})
    case Fail{refusal}:
      IO.bind(Res(Unit), Reply(U32), Sql.db.close(handle),
        _c => IO.pure(Reply(U32), Fail{refusal}))

# a reader of the file
def reader(path: String) -> IO(Reply(U32)):  # noqa: L001 talks to SQLite (trusted above)
  after(U32, U32, Sql.db.open(path), +handle =>
    IO.bind(Reply(Unit), Reply(U32), acts(reads_only(), handle),
      got => reader.set(got, handle)))

# `go` with one more reader, or those before it closed
def more(  # noqa: L001 talks to SQLite (trusted above)
  got: Reply(U32),
  had: List<&2, U32>,
  go: List<&2, U32> -> IO(Reply(List<&2, U32>))
) -> IO(Reply(List<&2, U32>)):
  match got:
    case Done{handle}:
      go(handle <> had)
    case Fail{refusal}:
      IO.bind(Unit, Reply(List<&2, U32>), shut.each(had), _u =>
        IO.pure(Reply(List<&2, U32>), Fail{refusal}))

# that many readers of the file, all or none
def opened.readers(
  count: Nat,
  +path: String,
  had: List<&2, U32>
) -> IO(Reply(List<&2, U32>)):
  match count:
    case 0n:
      IO.pure(Reply(List<&2, U32>), Done{had})
    case 1n+count:
      IO.bind(Reply(U32), Reply(List<&2, U32>), reader(path), got =>
        more(got, had, all => opened.readers(count, path, all)))

# the database with its readers, when it has any
def pooled(  # noqa: L001 talks to SQLite (trusted above)
  got: Reply(List<&2, U32>),
  +handle: U32,
  +writing: Chan(U32),
  +count: U32,
  tries: Nat
) -> IO(Reply(Db)):
  match got:
    case Fail{refusal}:
      IO.bind(Res(Unit), Reply(Db), Sql.db.close(handle),
        _c => IO.pure(Reply(Db), Fail{refusal}))
    case Done{handles}:
      do IO<Reply(Db)>:
        +reading : Chan(U32) <- Chan.new(U32, count)
        filled(handles, reading)
        +due : Chan(U32) <- Chan.new(U32, 1)
        put(due, Pool.limit())
        +gate : Chan(Unit) <- Chan.new(Unit, 1)
        unshut(gate)
        mark : Chan(Unit) <- Chan.new(Unit, 1)
        slow : Chan(Unit) <- marks(count)
        return Done{Db{handle, writing, reading, count, tries, due, gate, mark,
          slow}}

# the readers, if there are to be any
def readers.of(
  number: Nat,
  count: U32,
  path: String,
  +handle: U32,
  +writing: Chan(U32),
  +tries: Nat
) -> IO(Reply(Db)):
  match number:
    case 0n:
      do IO<Reply(Db)>:
        due : Chan(U32) <- Chan.new(U32, 1)
        gate : Chan(Unit) <- Chan.new(Unit, 1)
        mark : Chan(Unit) <- Chan.new(Unit, 1)
        slow : Chan(Unit) <- marks(0)
        return Done{Db{handle, writing, writing, 0, tries, due, gate, mark,
          slow}}
    case 1n+more:
      IO.bind(Reply(List<&2, U32>), Reply(Db),
        opened.readers(1n+more, path, Nil{}),
        got => pooled(got, handle, writing, count, tries))

# readers are opened for a database in WAL, and none for any other
def journaled(  # noqa: L001 talks to SQLite (trusted above)
  got: Reply(String),
  +path: String,
  asked: U32,
  +handle: U32,
  +writing: Chan(U32),
  +tries: Nat
) -> IO(Reply(Db)):
  match got:
    case Fail{refusal}:
      IO.bind(Res(Unit), Reply(Db), Sql.db.close(handle),
        _c => IO.pure(Reply(Db), Fail{refusal}))
    case Done{mode}:
      +count : U32 = Pool.readers(mode, asked)
      readers.of(U32.to_nat(count), count, path, handle, writing, tries)

# the text that a statement answers first
def word(handle: U32, sql: String) -> IO(Reply(String)):  # noqa: L001 talks to SQLite (trusted above)
  once(String, False{}, handle, sql, statement =>
    after(String, String, Sql.stmt.column.text(statement, 0),
      txt => IO.pure(Reply(String), Done{txt})))

# a database that is not as it should be is closed again, one that is gets its
# readers
def opened(  # noqa: L001 talks to SQLite (trusted above)
  got: Reply(Unit),
  path: String,
  asked: U32,
  +handle: U32,
  writing: Chan(U32),
  tries: Nat
) -> IO(Reply(Db)):
  match got:
    case Done{_}:
      IO.bind(Reply(String), Reply(Db), word(handle, "PRAGMA journal_mode"),
        mode => journaled(mode, path, asked, handle, writing, tries))
    case Fail{refusal}:
      IO.bind(Res(Unit), Reply(Db), Sql.db.close(handle),
        _c => IO.pure(Reply(Db), Fail{refusal}))

# opens it, on a runtime that src/held.c can trust
def opening(  # noqa: L001 talks to SQLite (trusted above)
  named: Bool,
  asked: U32,
  +path: String,
  patience: U32,
  +upgrades: List<&2, List<&2, String>>,
  +queries: List<&2, Q.Query>
) -> IO(Reply(Db)):
  match named:
    case False{}:
      IO.pure(Reply(Db), Fail{R.Refusal{R.Other{},
        "this Bend's runtime doesn't name computations as ezsqlite needs (src/held.c)"}})
    case True{}:
      after(U32, Db, Sql.db.open(path), +handle =>
        do IO<Reply(Db)>:
          +writing : Chan(U32) <- Chan.new(U32, 1)
          +gate : Chan(Unit) <- Chan.new(Unit, 1)
          _s : Result<&1, &1, U32, Unit> <- Chan.send(U32, writing, handle)
          +tries : Nat = U32.to_nat(U32.div(patience, 10))
          # no step of this one looks at a gate or takes a marked step's turn:
          # it writes, and has no readers. So one channel stands for all three
          got : Reply(Unit) <- then(Unit, Unit, set(tries, handle),
            _u => write(Unit, Db{handle, writing, writing, 0, tries, writing, gate,
              gate, gate},
              +conn =>
              then(Unit, Unit, upgrade(upgrades, conn),
                _u => check(queries, conn))))
          opened(got, path, asked, handle, writing, tries))

# `open`, with another number of readers than 2: 0 has every step take turns on
# one connection
def open_with(  # noqa: L001 talks to SQLite (trusted above)
  asked: U32,
  path: String,
  patience: U32,
  upgrades: List<&2, List<&2, String>>,
  queries: List<&2, Q.Query>
) -> IO(Reply(Db)):
  IO.bind(Bool, Reply(Db), Held.named(), named =>
    opening(named, asked, path, patience, upgrades, queries))

# the database of a file, brought up to these upgrades, when it takes all of
# these queries. A step waits up to `patience` ms for other programs' writes
def open(  # noqa: L001 talks to SQLite (trusted above)
  path: String,
  patience: U32,
  upgrades: List<&2, List<&2, String>>,
  queries: List<&2, Q.Query>
) -> IO(Reply(Db)):
  open_with(2, path, patience, upgrades, queries)

# a list of the connection that was had, if one was
def had(got: Maybe<&1, U32>) -> List<&2, U32>:  # noqa: L001 talks to SQLite (trusted above)
  match got:
    case None{}:
      Nil{}
    case Some{handle}:
      [handle]

# closes the readers, each once its step is over
def drained(count: Nat, +turns: Chan(U32)) -> IO(Unit):  # noqa: L001 talks to SQLite (trusted above)
  match count:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+count:
      IO.bind(Maybe<&1, U32>, Unit, Chan.recv(U32, turns), got =>
        IO.bind(Unit, Unit, shut.each(had(got)),
          _u => drained(count, turns)))

# every marked step's turn: by then each that ran or waited is over
def emptied.marks(count: Nat, +turns: Chan(Unit)) -> IO(Unit):
  match count:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+count:
      IO.bind(Maybe<&1, Unit>, Unit, Chan.recv(Unit, turns),
        _t => emptied.marks(count, turns))

# once no step has a connection: who waits for one still is told the database is
# closed, as is who asks from now on
def done(  # noqa: L001 talks to SQLite (trusted above)
  +handle: U32,
  writing: Chan(U32),
  reading: Chan(U32),
  slow: Chan(Unit)
) -> IO(Reply(Unit)):
  do IO<Reply(Unit)>:
    Chan.close(U32, writing)
    Chan.close(U32, reading)
    Chan.close(Unit, slow)
    after(Unit, Unit, Sql.db.close(handle),
      _v => IO.pure(Reply(Unit), Done{Unit{}}))

# with readers, and the writer's turn had: the marked steps' turns, then each
# reader once its step is over
def drain(  # noqa: L001 talks to SQLite (trusted above)
  got: Maybe<&1, U32>,
  +handle: U32,
  +writing: Chan(U32),
  +reading: Chan(U32),
  +readers: U32,
  +slow: Chan(Unit),
  door: Door
) -> IO(Reply(Unit)):
  match got:
    case None{}:
      shut(Unit)
    case Some{_}:
      do IO<Reply(Unit)>:
        emptied.marks(Pool.slow(U32.to_nat(readers)), slow)
        door.through(door)
        drained(U32.to_nat(readers), reading)
        done(handle, writing, reading, slow)

# without readers, and the one marked turn had: the writer's
def alone.drain(
  got: Maybe<&1, Unit>,
  +handle: U32,
  +writing: Chan(U32),
  +slow: Chan(Unit)
) -> IO(Reply(Unit)):
  match got:
    case None{}:
      shut(Unit)
    case Some{_}:
      IO.bind(Maybe<&1, U32>, Reply(Unit), Chan.recv(U32, writing),
        _t => done(handle, writing, writing, slow))

# the database closed, unless it is. The turn asked for first is one there is
# only one of (laws/ClosingTakesOneFirst.bend)
def closed(  # noqa: L001 talks to SQLite (trusted above)
  writer: Bool,
  +handle: U32,
  +writing: Chan(U32),
  reading: Chan(U32),
  readers: U32,
  +slow: Chan(Unit),
  door: Door
) -> IO(Reply(Unit)):
  match writer:
    case True{}:
      IO.bind(Maybe<&1, U32>, Reply(Unit), Chan.recv(U32, writing),
        got => drain(got, handle, writing, reading, readers, slow, door))
    case False{}:
      IO.bind(Maybe<&1, Unit>, Reply(Unit), Chan.recv(Unit, slow),
        got => alone.drain(got, handle, writing, slow))

# closes it, once no step is running
def close(db: Db) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  Db{+handle, writing, +reading, +readers, _, _, gate, mark, slow} = db
  alone(Unit, handle, closed(Pool.writer_first(U32.to_nat(readers)), handle,
    writing, reading, readers, slow, Door{reading, gate, mark}))
