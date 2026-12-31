# A text is taken for a date-time exactly when it is RFC 3339's `date-time`, of
# a date and a time that exist: `YYYY-MM-DD`, `T`, `HH:MM:SS`, a fraction of a
# second or none, and the offset from UTC, `Z` or `+HH:MM` or `-HH:MM`. What the
# RFC leaves open, and what it allows that is not taken:
#
# - `T` and `Z` may be lower-case, as the RFC says. A space in place of the `T`
#   is not taken.
# - The offset has to be there: a time without one names no instant.
# - The day is one the month has, in the Gregorian calendar, the year 0000
#   counted as one: there is no 02-30, and 02-29 only in a leap year.
# - A second is 00 to 59. A leap second, `:60`, is refused: which minutes had
#   one can't be told from the text, and most that read a time can't hold one.
# - Hours are 00 to 23, of the time and of the offset, and minutes 00 to 59.
#
# What the handler gets is the text as it was sent (laws/TextsFitTheirForm.bend).
import Base
import ../src/form.bend as Form
import ./defs/Moments.bend as Defs

# LAW: a date-time written from parts that exist is taken
law written_taken:
  for +stamp: Defs.Stamp
  for +fraction: Defs.Fraction
  for +zone: Defs.Offset
  for +stamped: {Defs.stamped(stamp) == True{} : Bool}
  for +parted: {Defs.parted(fraction) == True{} : Bool}
  for +offsetted: {Defs.offsetted(zone) == True{} : Bool}
  {Form.date_time(Defs.written(stamp, fraction, zone)) == True{} : Bool}

# LAW: what is taken is a date-time written from parts that exist
law taken_written:
  for +text: String
  for +taken: {Form.date_time(text) == True{} : Bool}
  Defs.Written(text)
