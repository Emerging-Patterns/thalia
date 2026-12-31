# Typed SQLite, declared once: a query says what it asks for, what a row of it
# gives and its SQL. From that come the arguments it takes and the type of what
# comes back.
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
# step (`read`, `write`) is one transaction: all of it is kept, or nothing when
# it refuses. This file is the whole public interface.
#
# Proven (laws/): a query that compiles has a parameter for every `:name` and
# no other; each goes by its name; rows read back as the values they were; a
# step is kept whole or not at all, and waits for a busy database; upgrades run
# once and in order.
#
# Trusted, not proved: SQLite, from 3.45 on for floats in JSON, does what it
# says of BEGIN IMMEDIATE, COMMIT, ROLLBACK, `user_version` and JSON; the order
# of a query's rows stays when they are read out of it; the binding in sqlite/
# (bend-kit-sqlite, with a change: sqlite/CHANGES.md) hands texts on as they
# are; ezjson and ezschema by their own laws. This file is not in the laws, as
# it does the talking to SQLite: tests/ run it on real files.
#
# Also trusted, in C (sqlite/effs/sqlite.c): a step of SQLite's that is likely
# to be long runs off Bend's event loop, on a helper thread, so the program's
# other work goes on. That rests on `io_work`, which Bend's runtime does not
# document, on the helper touching nothing of Bend's, and on a statement being
# out of reach of every effect while it runs. A step here has its connection to
# itself (`lock`), so no query waits on SQLite for another's on the loop. That
# holds for a `Conn` used only inside its step: don't keep one, and don't fork
# queries on one.
#
# Not here: blobs (JSON has none; a query for one is refused), and more than one
# step at a time on a connection. A step that reads may write, and what it wrote
# is gone when it ends.
import Base
import ./sqlite/sqlite.bend as Sql
import 0xc5e55043351cdf0f8efa120da1a9b207/main.bend as E
import 0xc5e55043351cdf0f8efa120da1a9b207/src/shape.bend as S
import 0xc5e55043351cdf0f8efa120da1a9b207/src/number.bend as N
import ./src/reply.bend as R
import ./src/text.bend as Text
import ./src/query.bend as Q
import ./src/at.bend as At
import ./src/rows.bend as Rows
import ./src/step.bend as Step
import ./src/upgrade.bend as Upgrade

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

# an object of any members
def object() -> S.Shape:  # noqa: L001 ezschema's
  E.object()

# any value at all
def any() -> S.Shape:  # noqa: L001 ezschema's
  E.any()

# an object with these fields
def record(fields: List<&2, S.Field>) -> S.Shape:  # noqa: L001 ezschema's
  E.record(fields)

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

# what a refusal says to people
def why(refusal: R.Refusal) -> String:  # noqa: L001 re-export of R.why
  R.why(refusal)

# whether other programs kept the database busy
def is_busy(refusal: R.Refusal) -> Bool:  # noqa: L001 re-export of R.is_busy
  R.is_busy(refusal)

# whether a constraint would have been broken
def is_constraint(refusal: R.Refusal) -> Bool:  # noqa: L001 re-export of R.is_constraint
  R.is_constraint(refusal)

# whether a step refused by itself (`refuse`)
def is_own(refusal: R.Refusal) -> Bool:  # noqa: L001 re-export of R.is_own
  R.is_own(refusal)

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

# a database that is open, for one step at a time
type Db is Data:  # noqa: L001 holds a handle and a channel (trusted above)
  Db{handle: U32, lock: Chan(Unit), tries: Nat}

# its connection, which only a step has
type Conn is Data:  # noqa: L001 holds a handle (trusted above)
  Conn{handle: U32}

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
  Conn{handle} = conn
  ask(handle, Q.sql(query), Rows.args(Q.asks(query), value), Q.gives(query),
    most)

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
  Conn{+handle} = conn
  S.make.on(Q.asks(query), IO(Reply(U32)), value =>
    then(List<&2, S.Of(Q.gives(query))>, U32,
      values(query, 4294967295n, Conn{handle}, value),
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

# `got`, once a connection that had `query_only` on has it off
def unlocked(on: Bool, handle: U32, got: Reply(Unit)) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  match on:
    case True{}:
      IO.bind(Reply(Unit), Reply(Unit), act(handle, "PRAGMA query_only = OFF"),
        _r => IO.pure(Reply(Unit), got))
    case False{}:
      IO.pure(Reply(Unit), got)

# the same, by what SQLite said of it; off when it didn't say
def said.locked(was: Reply(U32), handle: U32, got: Reply(Unit)) -> IO(Reply(Unit)):
  match was:
    case Done{on}:
      unlocked(U32.is_ne(on, 0), handle, got)
    case Fail{_}:
      unlocked(True{}, handle, got)

# ends a step: COMMIT or ROLLBACK, and then the connection takes writes again.
# `asked` turns `query_only` on, and a step's own SQL may (a BEGIN after SQLite
# ended the transaction has either ending succeed), so it is read after both.
# Setting it has SQLite prepare every kept statement again, so it is only set
# when it is on
def ended(+handle: U32, sql: String) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  IO.bind(Reply(Unit), Reply(Unit), said(handle, sql), got =>
    IO.bind(Reply(U32), Reply(Unit), number(handle, "PRAGMA query_only"),
      was => said.locked(was, handle, got)))

# says one thing to SQLite around a step
def say(+handle: U32, saying: Step.Saying) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  match saying:
    case Step.Begin{True{}}:
      said(handle, "BEGIN IMMEDIATE")
    case Step.Begin{False{}}:
      IO.bind(Reply(Unit), Reply(Unit),
        then(Unit, Unit, said(handle, "BEGIN"),
          _u => said(handle, "PRAGMA schema_version")),
        got => begun(handle, got))
    case Step.Commit{}:
      ended(handle, "COMMIT")
    case Step.Rollback{}:
      ended(handle, "ROLLBACK")

# the program's other work goes on meanwhile
def wait() -> IO(Unit):  # noqa: L001 a sleep
  IO.sleep(10)

# a step with the connection to itself, in a transaction
def step(  # noqa: L001 talks to SQLite (trusted above)
  -A: Data,
  db: Db,
  writes: Bool,
  act: Conn -> IO(Reply(A))
) -> IO(Reply(A)):
  Db{+handle, +lock, tries} = db
  do IO<Reply(A)>:
    _taken : Maybe<&1, Unit> <- Chan.recv(Unit, lock)
    got : Reply(A) <- Step.within(~IO, ~IO.pure, ~IO.bind,
      ~(handle => saying => say(handle, saying)), ~wait(), A,
      tries, handle, writes, act(Conn{handle}))
    _back : Result<&1, &1, Unit, Unit> <- Chan.send(Unit, lock, Unit{})
    return got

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
  Conn{+handle} = conn
  then(U32, Unit, number(handle, "PRAGMA user_version"),
    had => upgrade.on(Upgrade.todo(U32.to_nat(had), upgrades),
      U32.from_nat(List.length(&2, List<&2, String>, upgrades)), handle))

# whether SQLite takes these queries: a name that the database lacks is told
def check(queries: List<&2, Q.Query>, +conn: Conn) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  match queries:
    case Nil{}:
      IO.pure(Reply(Unit), Done{Unit{}})
    case Con{+query, more}:
      Conn{+handle} = conn
      after(U32, Unit, Sql.stmt.prepare(handle, Q.sql(query)), statement =>
        after(Unit, Unit, Sql.stmt.finalize(statement),
          _u => check(more, Conn{handle})))

# what a database is told when it is opened. The wait for other programs is
# this module's own (`wait`), as SQLite's would hold up the whole program
def settings() -> List<&2, String>:  # noqa: L001 a list of texts
  ["PRAGMA busy_timeout = 0", "PRAGMA journal_mode = WAL",
    "PRAGMA foreign_keys = ON"]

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

# a database that is not as it should be is closed again
def opened(db: Db, got: Reply(Unit)) -> IO(Reply(Db)):  # noqa: L001 talks to SQLite (trusted above)
  match db got:
    case db Done{_}:
      IO.pure(Reply(Db), Done{db})
    case Db{handle, _, _} Fail{refusal}:
      IO.bind(Res(Unit), Reply(Db), Sql.db.close(handle),
        _c => IO.pure(Reply(Db), Fail{refusal}))

# the database of a file, brought up to these upgrades, when it takes all of
# these queries. A step waits up to `patience` ms for other programs' writes
def open(  # noqa: L001 talks to SQLite (trusted above)
  path: String,
  patience: U32,
  +upgrades: List<&2, List<&2, String>>,
  +queries: List<&2, Q.Query>
) -> IO(Reply(Db)):
  after(U32, Db, Sql.db.open(path), +handle =>
    do IO<Reply(Db)>:
      +lock : Chan(Unit) <- Chan.new(Unit, 1)
      _s : Result<&1, &1, Unit, Unit> <- Chan.send(Unit, lock, Unit{})
      +tries : Nat = U32.to_nat(U32.div(patience, 10))
      +db : Db = Db{handle, lock, tries}
      got : Reply(Unit) <- then(Unit, Unit, set(tries, handle),
        _u => write(Unit, db, +conn => then(Unit, Unit,
          upgrade(upgrades, conn), _u => check(queries, conn))))
      opened(db, got))

# closes it, once no step is running
def close(db: Db) -> IO(Reply(Unit)):  # noqa: L001 talks to SQLite (trusted above)
  Db{handle, lock, _} = db
  IO.bind(Maybe<&1, Unit>, Reply(Unit), Chan.recv(Unit, lock), _t =>
    after(Unit, Unit, Sql.db.close(handle),
      _u => IO.pure(Reply(Unit), Done{Unit{}})))
