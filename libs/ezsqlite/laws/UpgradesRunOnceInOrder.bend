# A database gets each upgrade once, in the order of the list. One that had the
# first few gets exactly the statements of the others, so a program with more
# upgrades goes on where an older one ended. One that had all gets none. One
# that had more than there are is refused, not touched.
#
# The upgrades and the new `user_version` are one step (main.bend, `upgrade`),
# which is kept whole or not at all: laws/StepsAreWholeOrNothing.bend. That
# `user_version` is part of a transaction is SQLite's word, and tested.
import Base
import ../src/upgrade.bend as Upgrade

# LAW: what a database that had the first upgrades needs is the others
law the_rest_is_left:
  for +had: List<&2, List<&2, String>>
  for +more: List<&2, List<&2, String>>
  {Upgrade.todo(List.length(&2, List<&2, String>, had),
      List.append(&2, List<&2, String>, had, more))
    == Upgrade.Todo{Upgrade.statements(more)} : Upgrade.Todo}

# LAW: all of them are those of the first and then those of the others: an old
# program and then a new one do what the new one does on an empty database
law in_order:
  for +had: List<&2, List<&2, String>>
  for +more: List<&2, List<&2, String>>
  {Upgrade.statements(List.append(&2, List<&2, String>, had, more))
    == List.append(&2, String, Upgrade.statements(had),
      Upgrade.statements(more)) : List<&2, String>}

# LAW: one that had them all needs nothing
law none_is_left:
  for +had: List<&2, List<&2, String>>
  {Upgrade.todo(List.length(&2, List<&2, String>, had), had)
    == Upgrade.Todo{Nil{}} : Upgrade.Todo}

# LAW: one that had more is refused
law newer_is_refused:
  for +known: List<&2, List<&2, String>>
  for +more: Nat
  {Upgrade.todo(
      Nat.add(List.length(&2, List<&2, String>, known), 1n+more), known)
    == Upgrade.Newer{} : Upgrade.Todo}
