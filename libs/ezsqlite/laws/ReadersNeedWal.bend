# A writing step waits for the writer's connection and a reading one for a
# reader's. A database has readers only when its journal is in WAL, as only then
# does one read while another writes: `:memory:` and a temporary database have
# none, and their steps take turns on one connection.
#
# That `PRAGMA journal_mode` answers `wal` only for a database in WAL is
# SQLite's word, and tested (tests/pool.bend).
import Base
import ../src/pool.bend as Pool

# LAW: a writing step takes the writer
law a_write_takes_the_writer:
  for -A: Data
  for writer: A
  for reader: A
  {Pool.lane(A, True{}, writer, reader) == writer : A}

# LAW: a reading one takes a reader
law a_read_takes_a_reader:
  for -A: Data
  for writer: A
  for reader: A
  {Pool.lane(A, False{}, writer, reader) == reader : A}

# LAW: in WAL there are as many readers as were asked for
law wal_has_readers:
  for asked: U32
  {Pool.readers("wal", asked) == asked : U32}

# LAW: in any other mode there are none
law no_other_mode_does:
  for +mode: String
  for +asked: U32
  for +other: {String.eq(mode, "wal") == False{} : Bool}
  {Pool.readers(mode, asked) == 0 : U32}
