# ezsqlite

Typed SQLite for [Bend 2](https://github.com/bendlang/bend). Declare a query once, with its parameters and the columns of its rows, to get checked arguments and typed rows. Steps are whole transactions, and a database is upgraded when it is opened.

See [docs/reference.md](docs/reference.md) for the full API.

## Install

SQLite 3.45 or newer is needed at runtime: the system's `libsqlite3`, or the one `BEND_LIBSQLITE` names.

### Bend (without ez)

Under construction.

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

<!-- x-release-please-start-version -->
```bash
ez add Emerging-Patterns/thalia ezsqlite-v0.1.0 libs/ezschema/main.bend --rename ezschema
ez add Emerging-Patterns/thalia ezsqlite-v0.1.0 libs/ezsqlite/main.bend --rename ezsqlite
```
<!-- x-release-please-end -->

## Usage

```bend
import Base
import ./ezsqlite/main.bend as Db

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
```

Open a file with `Db.open("notes.db", 1000, upgrades(), [add(), by_done()])`; see [examples/demo/main.bend](examples/demo/main.bend) for a whole program.
