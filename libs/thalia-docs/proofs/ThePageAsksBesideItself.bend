# proofs of laws/ThePageAsksBesideItself.bend
import Base
import ../laws/ThePageAsksBesideItself.bend as Laws
import ../main.bend as Docs

# appending is the same however it is grouped
law grouped:
  for +one: String
  for +two: String
  for +three: String
  {String.append(String.append(one, two), three)
    == String.append(one, String.append(two, three)) : String}

def grouped(one, two, three):
  match one:
    case SNil{}:
      {==}
    case SCon{ch, more}:
      %grouped(more, two, three) :
        {SCon{ch, String.append(String.append(more, two), three)}
          == SCon{ch, _} : String}
      {==}

def Laws.each_part_climbs(above, below):
  match above:
    case SNil{}:
      {==}
    case SCon{+ch, +more}:
      +step = Bool.pick(String, Char.is_eq('/', ch), "../", "")
      +rest = String.append("../", Docs.ups(below))
      %Equal.sym(String, Docs.ups(String.append(more, SCon{'/', below})),
        String.append(Docs.ups(more), rest), Laws.each_part_climbs(more, below)) :
        {String.append(step, _)
          == String.append(String.append(step, Docs.ups(more)), rest) : String}
      %Equal.sym(String, String.append(String.append(step, Docs.ups(more)), rest),
        String.append(step, String.append(Docs.ups(more), rest)),
        grouped(step, Docs.ups(more), rest)) :
        {String.append(step, String.append(Docs.ups(more), rest)) == _ : String}
      {==}

def Laws.the_way_climbs_from_here(_path):
  {==}
