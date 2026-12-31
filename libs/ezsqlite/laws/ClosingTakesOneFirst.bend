# The first turn that `close` asks for is one there is only one of. So of two
# closes asked at once one has it and the other holds nothing while it waits:
# they can't have part each and wait for one another. With readers that turn is
# the writer's. Without, it is the marked steps' only one, which has to come
# first as those steps wait for the writer's connection.
#
# Internal. That the writer's channel holds one turn, and that close asks in
# this order, is main.bend's (tests/closed.bend).
#
# also rests on: laws/SlowStepsLeaveAReader.bend
import Base
import ../src/pool.bend as Pool

# LAW: when close doesn't take the writer first, there is one marked turn
law a_close_takes_first_what_there_is_one_of:
  for +readers: Nat
  for +marks: {Pool.writer_first(readers) == False{} : Bool}
  {Pool.slow(readers) == 1n : Nat}
