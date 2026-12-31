# What SQLite could not do is told by its number, never by its text: a database
# that is busy (BUSY 5, LOCKED 6), one that can't be written (READONLY 8), a
# failed read or write (IOERR 10), a damaged file or none (CORRUPT 11, NOTADB
# 26), no room (FULL 13) and a constraint (CONSTRAINT 19). Every other number is
# told as anything else. An extended number says more in its upper bytes; its
# lowest byte is what picks the reason. A constraint keeps the whole number,
# which says which: UNIQUE 2067, PRIMARY KEY 1555 and a rowid 2579 are a value
# that isn't the only one of its kind, and FOREIGN KEY is 787. NOT NULL (1299),
# CHECK (275) and every other is neither. That these are SQLite's numbers, and what SQLite
# gives them for, is trusted (sqlite3.h). A server answers 503 while a database
# is busy, full, read-only or closed, and 500 else.
import Base
import ../src/reply.bend as R
import ../src/rows.bend as Rows

# whether a primary number is one of those that are named
def named(+primary: U32) -> Bool:
  Bool.or(U32.is_eq(primary, 5), Bool.or(U32.is_eq(primary, 6),
    Bool.or(U32.is_eq(primary, 8), Bool.or(U32.is_eq(primary, 10),
      Bool.or(U32.is_eq(primary, 11), Bool.or(U32.is_eq(primary, 13),
        Bool.or(U32.is_eq(primary, 19), U32.is_eq(primary, 26))))))))

# LAW: 5 is a busy database
law busy_is_busy:
  for +code: U32
  for +here: {U32.and(code, 255) == 5 : U32}
  {Rows.reason(code) == R.Busy{} : R.Reason}

# LAW: 6 is a busy database
law locked_is_busy:
  for +code: U32
  for +here: {U32.and(code, 255) == 6 : U32}
  {Rows.reason(code) == R.Busy{} : R.Reason}

# LAW: 8 is a database that can't be written
law readonly_is_readonly:
  for +code: U32
  for +here: {U32.and(code, 255) == 8 : U32}
  {Rows.reason(code) == R.ReadOnly{} : R.Reason}

# LAW: 10 is a failed read or write
law ioerr_is_io:
  for +code: U32
  for +here: {U32.and(code, 255) == 10 : U32}
  {Rows.reason(code) == R.Io{} : R.Reason}

# LAW: 11 is a damaged file
law corrupt_is_corrupt:
  for +code: U32
  for +here: {U32.and(code, 255) == 11 : U32}
  {Rows.reason(code) == R.Corrupt{} : R.Reason}

# LAW: 26 is a file that is no database
law notadb_is_corrupt:
  for +code: U32
  for +here: {U32.and(code, 255) == 26 : U32}
  {Rows.reason(code) == R.Corrupt{} : R.Reason}

# LAW: 13 is no room
law full_is_full:
  for +code: U32
  for +here: {U32.and(code, 255) == 13 : U32}
  {Rows.reason(code) == R.Full{} : R.Reason}

# LAW: 19 is a constraint, and keeps its whole number
law constraint_is_broken:
  for +code: U32
  for +here: {U32.and(code, 255) == 19 : U32}
  {Rows.reason(code) == R.Broken{code} : R.Reason}

# LAW: every other number is anything else
law the_rest_is_other:
  for +code: U32
  for +unnamed: {named(U32.and(code, 255)) == False{} : Bool}
  {Rows.reason(code) == R.Other{} : R.Reason}

# LAW: a stop keeps the status it was given
law stop_keeps_status:
  for +status: U32
  for +at: List<&2, String>
  for +why: String
  {R.status(R.Refusal{R.Told{status, at}, why}) == status : U32}

# LAW: the status of each other reason
law status_by_reason:
  for +why: String
  ({R.status(R.Refusal{R.Busy{}, why}) == 503 : U32}
    & {R.status(R.Refusal{R.Full{}, why}) == 503 : U32}
    & {R.status(R.Refusal{R.ReadOnly{}, why}) == 503 : U32}
    & {R.status(R.Refusal{R.Broken{2067}, why}) == 500 : U32}
    & {R.status(R.Refusal{R.Own{}, why}) == 500 : U32}
    & {R.status(R.Refusal{R.Io{}, why}) == 500 : U32}
    & {R.status(R.Refusal{R.Corrupt{}, why}) == 500 : U32}
    & {R.status(R.Refusal{R.Closed{}, why}) == 503 : U32}
    & {R.status(R.Refusal{R.Other{}, why}) == 500 : U32})
