# proofs of laws/UpgradesRunOnceInOrder.bend
import Base
import ../src/upgrade.bend as Upgrade
import ../laws/UpgradesRunOnceInOrder.bend as Laws

def Laws.the_rest_is_left(had, more):
  match had:
    case Nil{}:
      {==}
    case Con{_, +others}:
      Laws.the_rest_is_left(others, more)

# appending goes from the left or from the right
law append_assoc:
  for +one: List<&2, String>
  for +two: List<&2, String>
  for +three: List<&2, String>
  {List.append(&2, String, one, List.append(&2, String, two, three))
    == List.append(&2, String, List.append(&2, String, one, two), three)
    : List<&2, String>}

def append_assoc(one, two, three):
  match one:
    case Nil{}:
      {==}
    case Con{+txt, +more}:
      %append_assoc(more, two, three) :
        {txt <> List.append(&2, String, more,
            List.append(&2, String, two, three)) == txt <> _ : List<&2, String>}
      {==}

def Laws.in_order(had, more):
  match had:
    case Nil{}:
      {==}
    case Con{+first, +others}:
      %append_assoc(first, Upgrade.statements(others), Upgrade.statements(more))
        : {List.append(&2, String, first, Upgrade.statements(
            List.append(&2, List<&2, String>, others, more))) == _
          : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>,
        rest => List.append(&2, String, first, rest),
        Upgrade.statements(List.append(&2, List<&2, String>, others, more)),
        List.append(&2, String, Upgrade.statements(others),
          Upgrade.statements(more)), Laws.in_order(others, more))

def Laws.none_is_left(had):
  match had:
    case Nil{}:
      {==}
    case Con{_, +others}:
      Laws.none_is_left(others)

def Laws.newer_is_refused(known, more):
  match known:
    case Nil{}:
      {==}
    case Con{_, +others}:
      Laws.newer_is_refused(others, more)
