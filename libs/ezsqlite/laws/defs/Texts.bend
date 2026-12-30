# A text put together again from what it was cut into.
import Base
import ../../src/text.bend as Text

# parameters, each with its colon, and the text between them
def slots.joined(slots: List<&2, Text.Slot>) -> String:
  match slots:
    case Nil{}:
      ""
    case Con{Text.Slot{name, after}, more}:
      SCon{':', String.append(name,
        String.append(after, slots.joined(more)))}

# a text from its cut
def joined(cut: Text.Cut) -> String:
  Text.Cut{name, after, slots} = cut
  String.append(name, String.append(after, slots.joined(slots)))
