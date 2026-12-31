# ezsqlite reference

`Db` is this library. Its shapes and fields are [ezschema](../../ezschema/)'s, under the same names.

## Columns

Parameters and rows are records of ezschema's [shapes](../../ezschema/docs/reference.md#shapes-and-fields).

| Shape | In a column |
| :-- | :-- |
| `text()`, `text.between(1, 200)`, `date_time()`, `one_of(names)` | the text |
| `whole()`, `between(1, 50)`, `integer()`, `integer.between(..)`, `decimal()` | the number |
| `flag()` | 1 or 0 |
| `list(shape)`, `map(shape)`, `record(fields)`, `record.strict(fields)`, `object()`, `any()` | JSON in a text |
| `nullable(shape)`, or a field that is `optional` | as `shape`, or NULL |

A NULL in a column whose field is `optional` of a `nullable` shape is `Some{None}`: the column is there and holds nothing. In any other `optional` field it is `None`. An `omittable` field that is left out is NULL in its column, and a NULL there gives the handler `None`, or `Some{None}` where the shape is `nullable`, as in an `optional` column.

A `record.strict` as a row is read as a `record` is: a column it doesn't declare is left alone. In the JSON of a column, a member it has no field for is a row that isn't as declared.

A row that isn't as declared is refused with what is wrong, never guessed at.
Blobs are refused too.

## Queries

A parameter is `:name` in the text, and a field of the same name.

| Query | |
| :-- | :-- |
| `select(asks, gives, sql)` | any SELECT whose columns are named as `gives` says |
| `change(asks, gives, sql)` | an INSERT, UPDATE or DELETE without its RETURNING; it gives these columns of each row it changed |
| `insert(table, row, gives, tail)` | the insert of one record; `tail` may be an `ON CONFLICT ..` |
| `insert_all(table, row, tail)` | the insert of a list of records, its one parameter `rows` |

`only(shape, names)` is a record of some of another's fields, `nothing()` one without any, and `at(shape, name, row)` a row's field.

A query runs within a step. Its arguments follow by name, in the order they are declared:

| Call | Answers |
| :-- | :-- |
| `all(query, conn)("done", False{})` | every row |
| `first(query, conn)(..)` | the first row, if there is one |
| `run(query, conn)(..)` | how many rows were changed |

## Steps

A step is one transaction, and has a connection to itself.

| Step | |
| :-- | :-- |
| `write(A, db, conn => ..)` | all it did is kept when it answers `Done`, nothing when it refuses |
| `read(A, db, conn => ..)` | all it sees is of one moment; it changes nothing: a change in it is refused |
| `read_slow(A, db, conn => ..)` | `read`, for a step that takes long: [a reader is left to the others](#slow-reading-steps) |

`then` hands a query's answer to the next one, or stops at a refusal; `reading` does so with an end that needs no IO:

```
Db.then(A, B, first, a => second(a))
```

The `conn` of a step is a `Db.Conn`. A function that runs queries takes it as an argument, `+conn: Db.Conn`.

A step says no with `Db.stop(A, status, at, msg)`: the status a client is to get, where in what it sent the fault is (`[]` for no place) and what it is told. Nothing the step wrote is kept.

```
Db.stop(U32, 409, ["email"], "has already been taken")
```

`Db.refuse(A, why)` is the answer of a step that refuses with a text only, a `Db.Reply(A)` and not a step: in a step give it with `IO.pure`.

### A constraint that is the client's fault

A title that is taken, or an id that names nothing, is for the client to hear of. `on_unique` and `on_foreign` make a `stop` of those two, with a status, a place and a message, and leave every other refusal as it is:

| | Makes a `stop` of |
| :-- | :-- |
| `on_unique(A, step, status, at, msg)` | UNIQUE (SQLite's 2067), PRIMARY KEY (1555) and a rowid (2579) |
| `on_foreign(A, step, status, at, msg)` | FOREIGN KEY (787) |

A NOT NULL, a CHECK or a trigger's `RAISE` that breaks is your program's fault: it stays a 500 whose `why` is logged. `is_constraint` is true of all of them.

```bend
def items() -> List<&2, List<&2, String>>:
  [["CREATE TABLE items (id INTEGER PRIMARY KEY, title TEXT NOT NULL UNIQUE)",
    "CREATE TABLE loans (item INT PRIMARY KEY REFERENCES items(id), who TEXT NOT NULL)"]]

def shelve() -> Db.Query():
  Db.change([Db.field("title", Db.text())], Db.nothing(),
    "INSERT INTO items (title) VALUES (:title)")

def lend() -> Db.Query():
  Db.change([Db.field("item", Db.whole()), Db.field("who", Db.text())],
    Db.nothing(), "INSERT INTO loans (item, who) VALUES (:item, :who)")

# a new item: 409 for a title that another has
def shelved(+db: Db.Db, +title: String) -> IO(Db.Reply(U32)):
  Db.on_unique(U32,
    Db.write(U32, db, conn => Db.run(shelve(), conn)("title", title)),
    409, ["title"], "has already been taken")

# a loan: 404 for an item that isn't there, 409 for one that is lent
def lent(+db: Db.Db, +item: U32, +who: String) -> IO(Db.Reply(U32)):
  Db.on_unique(U32,
    Db.on_foreign(U32,
      Db.write(U32, db, conn => Db.run(lend(), conn)("item", item, "who", who)),
      404, ["item"], "no such item"),
    409, ["item"], "is lent already")
```

`Db.answer` then answers them as it does any `stop`.

Give them the whole `write`, as above. A query inside the step can be given to them too, which says which of several queries broke, but not for a foreign key that is [deferred](https://sqlite.org/foreignkeys.html#fk_deferred) (`DEFERRABLE INITIALLY DEFERRED`): SQLite tells of an ordinary one as the statement runs, and of a deferred one only at COMMIT, after the step has answered. Around the `write`, both are seen. Either way nothing the step wrote is kept.

A foreign key breaks from both ends: taking an item away that a loan still points to is refused as one too, so there the message is another, such as 409.

Writing steps take turns on one connection. Reading steps have two others, so they go on beside each other and beside a write. A reading step sees what was committed when it began: after a `write` has answered, every step that begins sees it, and one that began earlier doesn't.

`open_with(readers, path, ..)` takes another number than 2. It is how many reading steps run at once: with two, one slow query no longer holds up the other reads, and two slow ones do. Each reader takes about 2 MB per open database once it has read much. With 0 there are none, and all steps take turns on one connection, so one slow query holds up every step.

### Slow reading steps

A step that you know takes long, such as a report or a search through a whole table, can be marked: call `read_slow` where you would call `read`. It does the same, but only so many marked steps run at once, one fewer than there are readers. So one reader is always left for the steps you didn't mark. The other marked steps wait their turn, in the order they came, and hold no reader meanwhile.

```
Db.read_slow(List<&2, Db.Of(note())>, db, conn =>
  Db.all(yearly(), conn)("year", 2026))
```

- Mark a step that takes much longer than your others. Don't mark quick ones: they would wait behind the slow ones.
- A slow step that nobody marked still blocks: with two readers, two of them hold both, and the other reads wait.
- Only reading steps can be marked. A slow write still holds up the other writes.
- There is no limit on how many wait, and each still runs when its turn comes, though the client that asked may have left.
- With the 2 readers of `open`, marked steps run one at a time. An app that wants two slow steps at once opens 3 readers.
- With one reader or none, and so in a database that isn't in WAL, marked steps also run one at a time, and no reader is left: with one reader the other reading steps wait for the marked one, and with none every step does.

A query that changes (`change`, `insert`, `insert_all`) is refused in a `read` step, with a message that says to use `write`.

A database has readers only in WAL, which `open` puts a file into. `:memory:`, a temporary database and a file system without WAL have none, and there all steps take turns. SQLite only starts its `-wal` file over when no step is reading it, so reading steps that overlap without a pause would keep it growing. Once it is over 64 MiB, a writing step has it emptied: after its answer is given, new reading steps wait, those running end, and the file is cut to nothing. The next writes wait meanwhile. This takes tens of milliseconds and as long as the longest reading step still running, but no longer than `patience` (1 s if that is less). A step that runs longer than that, or another program that reads the file, keeps it from being emptied: then writing goes on, the file grows, and it is tried again 16 MiB later, so such a program, if it never stops reading, grows the file without end. Once nothing is in the way the file is cut back to 64 MiB or less.

A step can't start another on the same database, nor close it: that is refused, as it would wait for itself. A program built to JavaScript, and a computation that a step forks and waits for, are not told so and wait for ever. Use a `Conn` only inside its step, one query after the other: kept or forked, its queries would run outside the transaction, or hold up the whole program.

## What changed

For a program written for the version with one connection:

- A change (`change`, `insert`, `insert_all`) in a `read` step is refused. Use `write`.
- A step inside a step of the same database is refused, where it waited for ever.
- What a step sets on its connection stays on the writer: `PRAGMA` settings, `ATTACH`, and temp tables, views and triggers. A `read` step runs on another connection and doesn't see them. Those that change what a read gives are `case_sensitive_like`, `reverse_unordered_selects` and `trusted_schema`, and with `ATTACH` or a temp object a read that names it is refused as `no such table`. `PRAGMA locking_mode = EXCLUSIVE` shuts the other connections out: steps are refused as busy.
- A database in WAL has three connections.

`open_with(0, path, ..)` goes back to one connection, where reads see all of the above. The two refusals stay.

## While a query runs

A statement that took long lately, or wasn't run yet, runs off the program's event loop, so requests that need no database are answered meanwhile. Quick ones stay on the loop, as a hand-off costs more than they do. This is for a program built with `bend -o` to a native binary; on the JavaScript lane every statement runs in place.

- A slow step holds its own connection: other reading steps go on while there is a reader left, and writing steps wait their turn, without holding up anything else.
- A statement that was quick and turns slow (other parameters, a cold disk) holds up the program once, and is moved off the loop for its next runs.

## Opening

`open(path, patience, upgrades, queries)` makes the file when there is none, runs the upgrades it hasn't had, and has SQLite look at the queries, so that a column the tables lack is told at once. A step waits up to `patience` milliseconds for another program's write.

One `open` takes about 240 queries: past that the build fails with `an arity over 247`, which is Bend's limit on what a function has at hand.

An upgrade is a list of statements. The list only grows: a file remembers in `user_version` how many it had. One that had more than the program knows is refused.

`close(db)` lets the running steps end first, and those that wait for their turn. After it, `read`, `write`, `read_slow` and `close` itself answer `Fail` at once, and `Db.why` of it is `the database is closed`: a request that arrives while a server stops gets that. A step asked for while `close` still waits either runs or gets the same answer when `close` is done.

## The file under a running program

Don't move, replace or delete a database file that a program has open, or its `-wal` and `-shm` files. The program goes on with the file it opened: writes are still answered `Done`, some reads are refused with `disk I/O error`, and writes that were answered can be gone once it ends. ezsqlite does not check for this. Stop the program first. To copy a database that is in use, have another program use SQLite's [backup](https://sqlite.org/backup.html) (`sqlite3 notes.db ".backup copy.db"`) or [`VACUUM INTO`](https://sqlite.org/lang_vacuum.html#vacuuminto) (`sqlite3 notes.db "VACUUM INTO 'copy.db'"`), not copy the file. A step is a transaction, and SQLite takes no `VACUUM` in one.

## Answers

Every call answers a `Db.Reply(A)`, which is Base's `Result`: `Done{value}`, or `Fail{refusal}`. `Db.why(refusal)` is its text, and one of these is so:

| | When |
| :-- | :-- |
| `is_busy(refusal)` | another program kept the database busy for longer than `patience` |
| `is_constraint(refusal)` | a constraint: UNIQUE, NOT NULL, CHECK, a foreign key, `RAISE(ABORT, ..)`; [which of them](#a-constraint-that-is-the-clients-fault) decides what `on_unique` and `on_foreign` take |
| `is_own(refusal)` | the step refused by itself, with `Db.stop` or `Db.refuse` |
| `is_full(refusal)` | no room for what was to be written: the disk is full, or the database is at `max_page_count` |
| `is_readonly(refusal)` | the database can't be written: the file or its directory is read-only |
| `is_io(refusal)` | reading or writing its files failed |
| `is_corrupt(refusal)` | the file is damaged, or is no database |
| `is_closed(refusal)` | the database has been closed: a request that arrives while a server stops |
| none of them | any other error, a row that isn't as declared, a SQLite before 3.45 |

The reason comes from SQLite's number for the error, never from the text of it. A constraint's text names what SQLite names: `UNIQUE constraint failed: notes.title`, `NOT NULL constraint failed: notes.title`, `CHECK constraint failed: length(title) > 0`, and for a foreign key only `FOREIGN KEY constraint failed`.

SQLite tells some failed reads (EIO) as `database disk image is malformed`, so `is_corrupt` can be a disk that failed rather than a file that is damaged: see the system's log before giving the file up.

### Behind a server

`Db.answer(A, R, step, log, ok, no)` runs a step and makes of it what a client is answered, of whatever type `R` the server has:

| The step gave | The answer | `log` |
| :-- | :-- | :-- |
| `Done{value}` | `ok(value)` | |
| a `Db.stop` | `no(status, at, msg)`, its own three | |
| anything else, a `Db.refuse` too | `no(Db.status(refusal), [], "the database refused")` | is given `Db.why(refusal)` |

`Db.why` can name tables and columns, quote a `CHECK`, and a row that isn't as declared is told with its values, so it is for whoever runs the server and not for the client. `Db.status(refusal)` is 503 while the database is busy, full, read-only or closed and 500 else, and a stop's own status. `ok : A -> R`, `no : U32 -> List<&2, String> -> String -> R` and `log : String -> IO(Unit)` are the server's. ezhttp's `log.err` writes a line that is dropped when stderr can't take it, where `IO.print_err` would end the server. With thalia, [examples/api](../examples/api/main.bend) writes it once:

```
def answer(-A: Data, step: IO(Db.Reply(A))) -> IO(T.Reply<A>):
  Db.answer(A, T.Reply<A>, step, Log.log.err, value => T.Ok{value},
    status => _at => msg => T.No{status, msg})
```

## What doesn't compile

The error gives the reason:

```
Db.select([Db.field("done", Db.flag())], note(), "SELECT * FROM notes WHERE done = :dome")
- observed : QueryDeclaredWrong<":dome in the text is no parameter">

Db.all(by_done(), conn)("dome", False{})
- observed : TheNextFieldIs<"done", "dome">

Db.at(note(), "txet", row)
- observed : NoFieldNamed<"txet">
```

## What is proven

[laws/](../laws) states each guarantee, and `bend PROOF.bend` checks them:

- a query that compiles has a parameter for every `:name` and no other
- each value goes by its parameter's name
- rows read back as the values their columns hold, none left out and in order
- a step is kept whole or not at all, and is tried again while the database is busy
- a change in a reading step is refused before SQLite hears of it
- writing steps take the writer and reading steps a reader, and only a database in WAL has readers
- of the marked slow steps, fewer run at once than there are readers, when there are two or more, and one otherwise
- a reading step that finds the WAL being emptied gives its turn back and runs nothing with it, so the emptying waits for the steps already running, and at most for one that looked in the very moment another did
- a reading step is sent to wait only for an emptying, and one that has waited keeps the next turn it gets, so a `close` asked meanwhile does not overtake it
- queries after each other stop at the first that is refused, and a refusal is one of those above
- an error of SQLite's gets its reason from its number, and every number not named there is none of them
- `on_unique` takes a UNIQUE, a PRIMARY KEY and a rowid by their numbers, `on_foreign` a foreign key, and both change nothing else; what a refused step wrote is not kept, with them or without
- a step that stops is refused with the status, place and message it was given, and they are what `Db.answer` answers with; whatever else is refused is logged once and answered by its reason alone
- upgrades run once and in order

That SQLite does what it says of transactions and JSON is trusted, as is the C that runs a statement off the loop ([sqlite/CHANGES.md](../sqlite/CHANGES.md)); [tests/](../tests) run it on real files, with several programs at once and with programs killed at any moment.

## Example

[examples/demo](../examples/demo/main.bend) keeps notes in a file:

```bash
bend examples/demo/main.bend -o demo
./demo notes.db
```

A record declared with ezschema is taken here as it is, and so is one of another package on ezschema, when all of them come from one tag. A program that names ezjson too takes the version in [ez.toml](../ez.toml).
