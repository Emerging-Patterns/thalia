# A number is told to have a fractional part only when it has one, however it
# is written. One that JavaScript writes with an exponent, such as 1e21 or
# 1e999999999, is judged by its digits and where its exponent puts the point: 0
# whatever the exponent, else whole when nothing but 0s is left behind the
# point. A whole one is past every bound, and is told of as that
# (laws/ReadValuesFit.bend). Internal: how src/long.bend judges the parts.
#
# Partly proven: how a text is cut into its parts is ezjson's, and that an
# exponent that fits a U32 moves the point by as much is in the words of
# `broken` in src/long.bend, not a law.
import Base
import ezjson@1.10.0.0/main.bend as Json
import ../src/number.bend as N
import ../src/check.bend as Check
import ../src/long.bend as Long

# LAW: digits that are all 0 are 0, whatever the exponent
law zero_is_zero:
  for +int: String
  for +frac: String
  for down: Bool
  for exp: N.Size
  for below: Bool
  for +zero: {Long.zeros(int ++ frac) == True{} : Bool}
  {Long.parted(int, frac, down, exp, below) == N.Is{N.Plus{0}} : N.Count}

# LAW: without digits behind the point or a `-` in the exponent, any other is
# whole, however large the exponent
law no_fraction_whole:
  for +int: String
  for exp: N.Size
  for below: Bool
  for +other: {Long.zeros(int ++ "") == False{} : Bool}
  {Long.parted(int, "", False{}, exp, below) == N.Far{below} : N.Count}

# LAW: with an exponent past a U32 it is whole, whatever is behind the point
law far_up_whole:
  for +int: String
  for +frac: String
  for below: Bool
  for +other: {Long.zeros(int ++ frac) == False{} : Bool}
  {Long.parted(int, frac, False{}, N.Past{}, below) == N.Far{below} : N.Count}

# LAW: and one that far down has a fraction
law far_down_broken:
  for +int: String
  for +frac: String
  for below: Bool
  for +other: {Long.zeros(int ++ frac) == False{} : Bool}
  {Long.parted(int, frac, True{}, N.Past{}, below) == N.Odd{} : N.Count}

# LAW: what neither the text nor JavaScript's writing of it reads is judged so
law long_judged:
  for +raw: String
  for +own: {N.count(raw) == N.Odd{} : N.Count}
  for +js: {N.count(Maybe.default(&2, String, Json.num.js(raw), ""))
    == N.Odd{} : N.Count}
  {Check.count.num(N.count(raw), raw) == Long.read(raw) : N.Count}
