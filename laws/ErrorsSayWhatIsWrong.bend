# What is wrong is told under `detail`, as a list of all of it. Each is told as
# ezschema tells it (its law ErrorsSayWhatIsWrong), with its place first in `loc`;
# so is a member that no input is for.
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezjson@1.15.0.0/src/value.bend as Value
import ./defs/Errors.bend as Defs
import ../src/input.bend as I
import ../src/route.bend as R

# LAW: errors, and any other reason, are the `detail` of an answer
law detail_said:
  for +why: Value.Json
  {R.detail(why) == Json.obj([("detail", why)]) : Value.Json}

# LAW: a member that no input is for
law unknown_said:
  for +key: String
  for +value: Value.Json
  {I.stray(key, value) == Defs.error("extra_forbidden",
    [Json.str(key), Json.str("body")], "Extra inputs are not permitted", value)
    : Value.Json}
