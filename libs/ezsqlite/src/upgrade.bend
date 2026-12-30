# Which upgrades a database still needs. `PRAGMA user_version` holds how many
# it had; an upgrade is a list of statements.
import Base

# what is left to do: these statements in this order, or nothing can be, as the
# database had more upgrades than there are
type Todo is Data:
  Todo{statements: List<&2, String>}
  Newer{}

# the statements of some upgrades, in order
def statements(upgrades: List<&2, List<&2, String>>) -> List<&2, String>:
  match upgrades:
    case Nil{}:
      Nil{}
    case Con{upgrade, more}:
      List.append(&2, String, upgrade, statements(more))

# what a database that had `version` of these upgrades still needs
def todo(version: Nat, upgrades: List<&2, List<&2, String>>) -> Todo:
  match version upgrades:
    case 0n upgrades:
      Todo{statements(upgrades)}
    case 1n+version Con{_, more}:
      todo(version, more)
    case 1n+_ Nil{}:
      Newer{}
