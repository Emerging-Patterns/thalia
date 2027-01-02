# ezsqlite

Typed SQLite for [Bend 2](https://github.com/bendlang/bend). Declare a query once, with its parameters and the columns of its rows, to get checked arguments and typed rows. Steps are whole transactions, and a database is upgraded when it is opened.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

SQLite 3.45 or newer is needed at runtime: the system's `libsqlite3`, or the one `BEND_LIBSQLITE` names.

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run):

<!-- x-release-please-start-version -->
```bend
import emerging-ezsqlite@0.31.0.0/main.bend as Db
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/emerging-ezsqlite@0.31.0.0>.
<!-- x-release-please-end -->

### With ez

Start a project with [`ez`](https://github.com/Emerging-Patterns/ez), and add ezsqlite:

```bash
git init myapp && cd myapp
ez init myapp
git add -A
ez add Emerging-Patterns/thalia --package ezsqlite
```

## Usage

Put this in `main.bend`, with your own import lines in place of those with `0x...`:

```bend
import Base
import 0x.../main.bend as Db  # your line for ezsqlite

# a row of the table
def note() -> Db.Shape():
  Db.record([Db.field("id", Db.whole()), Db.field("text", Db.text()),
    Db.field("done", Db.flag())])

# what makes the database, and brings an older one up to date
def upgrades() -> List<&2, List<&2, String>>:
  [["CREATE TABLE notes (id INTEGER PRIMARY KEY, text TEXT NOT NULL, done INT NOT NULL DEFAULT 0)"]]

def add() -> Db.Query():
  Db.insert("notes", Db.only(note(), ["text"]), note(), "")

def by_done() -> Db.Query():
  Db.select([Db.field("done", Db.flag())], note(),
    "SELECT * FROM notes WHERE done = :done ORDER BY id")

# adds a note and reads those that are not done, all in one transaction
def added(+db: Db.Db, +text: String) -> IO(Db.Reply(List<&2, Db.Of(note())>)):
  Db.write(List<&2, Db.Of(note())>, db, +conn =>
    Db.then(List<&2, Db.Of(note())>, List<&2, Db.Of(note())>,
      Db.all(add(), conn)("text", text),
      _new => Db.all(by_done(), conn)("done", False{})))

# the notes as JSON, or why there are none
def told(answer: Db.Reply(List<&2, Db.Of(note())>)) -> String:
  match answer:
    case Done{notes}:
      Db.print(Db.list(note()), notes)
    case Fail{refusal}:
      Db.why(refusal)

# adds a note to the open file
def with(opened: Db.Reply(Db.Db)) -> IO(Unit):
  match opened:
    case Fail{refusal}:
      IO.print(Db.why(refusal))
    case Done{+db}:
      IO.bind(Db.Reply(List<&2, Db.Of(note())>), Unit, added(db, "milk"),
        answer => IO.print(told(answer)))

def main() -> IO(Unit):
  IO.bind(Db.Reply(Db.Db), Unit,
    Db.open("notes.db", 1000, upgrades(), [add(), by_done()]),
    opened => with(opened))
```

```bash
git add -A
ez lock
ez build
./bin/myapp.out
```

Without ez, run it with `bend main.bend`.

The first run prints `[{"id":1,"text":"milk","done":false}]`.

See [examples/demo/main.bend](examples/demo/main.bend) for a whole program. To serve a table over HTTP, see [examples/api/main.bend](examples/api/main.bend), which joins ezsqlite with [thalia](https://github.com/Emerging-Patterns/thalia).
