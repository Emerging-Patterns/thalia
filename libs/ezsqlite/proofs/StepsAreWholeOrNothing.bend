# proofs of laws/StepsAreWholeOrNothing.bend
import Base
import 0x2fe213fc28ca43d961ca4769e2026d80/src/facts/bools.bend as Bools
import ../src/reply.bend as R
import ../src/step.bend as Step
import ../laws/defs/World.bend as W
import ../laws/StepsAreWholeOrNothing.bend as Laws

# what is left to do once a step in a transaction has made this of the content
def rest(
  -A: Data,
  writes: Bool,
  kept: String,
  later: List<&2, W.Turn>,
  got: String & R.Reply(A)
) -> W.World & R.Reply(A):
  W.bind.on(R.Reply(A), R.Reply(A), W.opened(A, kept, later, got),
    reply => Step.ended(~W.Act, ~W.pure, ~W.bind, ~W.say, A, 0, writes, reply))

# that is what `run` comes to when BEGIN is done
law begun:
  for -A: Data
  for +tries: Nat
  for +writes: Bool
  for step: W.Does(A)
  for +kept: String
  for +later: List<&2, W.Turn>
  for -got: String & R.Reply(A)
  for +did: {step(kept) == got : String & R.Reply(A)}
  {W.run(A, tries, writes, step, W.World{kept, None{}, W.Goes{} <> later})
    == rest(A, writes, kept, later, got) : W.World & R.Reply(A)}

def begun(A, tries, writes, step, kept, later, got, did):
  match tries:
    case 0n:
      %did : {rest(A, writes, kept, later, step(kept))
        == rest(A, writes, kept, later, _) : W.World & R.Reply(A)}
      {==}
    case 1n+_:
      %did : {rest(A, writes, kept, later, step(kept))
        == rest(A, writes, kept, later, _) : W.World & R.Reply(A)}
      {==}

def Laws.answered_is_kept(A, tries, step, kept, after, value, later, did):
  begun(A, tries, True{}, step, kept, W.Goes{} <> later, (after, Done{value}),
    did)

def Laws.refused_is_undone(
  A,
  tries,
  writes,
  step,
  kept,
  after,
  refusal,
  later,
  did
):
  match writes:
    case True{}:
      begun(A, tries, True{}, step, kept, later, (after, Fail{refusal}),
        did)
    case False{}:
      begun(A, tries, False{}, step, kept, later, (after, Fail{refusal}),
        did)

def Laws.read_is_undone(A, tries, step, kept, after, reply, later, did):
  match reply:
    case Done{value}:
      begun(A, tries, False{}, step, kept, later, (after, Done{value}), did)
    case Fail{refusal}:
      begun(A, tries, False{}, step, kept, later, (after, Fail{refusal}),
        did)

def Laws.uncommitted_is_undone(
  A,
  tries,
  step,
  kept,
  after,
  value,
  why,
  later,
  did
):
  begun(A, tries, True{}, step, kept, W.Breaks{why} <> later,
    (after, Done{value}), did)

def Laws.busy_is_waited_for(A, tries, writes, step, kept, now, later):
  {==}

def Laws.wait_ends(A, writes, step, kept, now, later):
  {==}

def Laws.unbegun_is_not_done(A, tries, writes, step, kept, why, later, other):
  match tries why:
    case 0n R.Refusal{R.Broken{_}, _}:
      {==}
    case 0n R.Refusal{R.Own{}, _}:
      {==}
    case 0n R.Refusal{R.Other{}, _}:
      {==}
    case 0n R.Refusal{R.Full{}, _}:
      {==}
    case 0n R.Refusal{R.ReadOnly{}, _}:
      {==}
    case 0n R.Refusal{R.Io{}, _}:
      {==}
    case 0n R.Refusal{R.Corrupt{}, _}:
      {==}
    case 0n R.Refusal{R.Closed{}, _}:
      {==}
    case 0n R.Refusal{R.Told{_, _}, _}:
      {==}
    case 1n+_ R.Refusal{R.Broken{_}, _}:
      {==}
    case 1n+_ R.Refusal{R.Own{}, _}:
      {==}
    case 1n+_ R.Refusal{R.Other{}, _}:
      {==}
    case 1n+_ R.Refusal{R.Full{}, _}:
      {==}
    case 1n+_ R.Refusal{R.ReadOnly{}, _}:
      {==}
    case 1n+_ R.Refusal{R.Io{}, _}:
      {==}
    case 1n+_ R.Refusal{R.Corrupt{}, _}:
      {==}
    case 1n+_ R.Refusal{R.Closed{}, _}:
      {==}
    case 1n+_ R.Refusal{R.Told{_, _}, _}:
      {==}
    case +tries R.Refusal{R.Busy{}, +says}:
      Empty.absurd({W.run(A, tries, writes, step,
          W.World{kept, None{}, W.Breaks{R.Refusal{R.Busy{}, says}} <> later})
        == (W.World{kept, None{}, later}, Fail{R.Refusal{R.Busy{}, says}})
        : W.World & R.Reply(A)},
        Bools.impossible(Equal.sym(Bool, True{}, False{}, other)))
