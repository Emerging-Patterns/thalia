# Whether the computation that asks is in a step of a database already: it would
# wait for itself there, for ever. Trusted (held.c): the native runtime names
# the computation. On the JavaScript lane nothing does, so there no step is
# told so.
import Base

# `True{}` when it was in none, and now it is in this one
def enter(db: U32) -> IO(Bool):  # noqa: L001 trusted (held.c)
  import "./held.c"
  import "./held.js"

# it is out of it again
def leave(db: U32) -> IO(Unit):  # noqa: L001 trusted (held.c)
  import "./held.c"
  import "./held.js"
