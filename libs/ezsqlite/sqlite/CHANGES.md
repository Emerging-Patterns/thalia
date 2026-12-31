# What is changed here

This is [bend-kit-sqlite](https://github.com/paymog/bend-kit/tree/main/sqlite)
0.1.1.0 by paymog, under the Apache License 2.0 (`LICENSE`). `sqlite.bend` is
as published; the two files in `effs/` are changed.

- Ids no longer run out. As published, each database and statement takes the
  next of 2^32 ids, and after the last every `db.open` and `stmt.prepare` fails
  with "out of handles", for a busy server within days. Ids now go round, past
  those in use. An id that was closed or finalized is given out again only after
  all the others.

- `stmt.prepare.kept` is added: the database keeps up to 64 statements by their
  SQL text, and `stmt.finalize` puts such a statement away, reset and with
  nothing bound, where it would finalize it. `sqlite3_clear_bindings` is loaded
  for it.
- `stmt.step` runs on a helper thread of Bend's runtime when its SQL text took
  over 100 us in one of its last 32 runs, or was not seen before. Otherwise it
  runs on the event loop, as before. What this trusts is said above the code.
- A statement whose step is running is out of reach of every effect ("bad
  handle"), and its database can't be closed.
- A database is opened with `SQLITE_OPEN_FULLMUTEX`, and error texts are read
  under the connection's mutex.
- Its C names and include guard are its own (`ez_`, by `#define` at the top,
  undone at the end), so that a program may import bend-kit-sqlite as well, and
  database ids start at 2147483648 so that neither takes the other's id for one
  of its own. This part is for living side by side, not for upstream. In
  JavaScript the copy has its own table of ids too.
- Three more functions of libsqlite3 are loaded: `sqlite3_db_mutex`,
  `sqlite3_mutex_enter`, `sqlite3_mutex_leave`.
- The build fails when Bend's `io_work` is missing or of another type.
- `db.wal.size(db)` answers the bytes of the database's WAL, from the file that
  `sqlite3_file_control` hands out; `sqlite3_file_control` is loaded for it.
- A database is opened with `SQLITE_OPEN_EXRESCODE`, in `sqlite.c` and in
  `sqlite.js`: an error comes with SQLite's extended result code, such as 2067
  for UNIQUE where 19 says only that a constraint failed. The lowest byte is the
  code as before. The flag is SQLite 3.37's; ezsqlite wants 3.45 anyway.
