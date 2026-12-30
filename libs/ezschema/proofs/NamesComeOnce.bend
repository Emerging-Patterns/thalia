# proofs of laws/NamesComeOnce.bend
import Base
import ../laws/NamesComeOnce.bend as Laws
import ../src/facts/objects.bend as Objects

def Laws.names_once(members):
  Objects.cells_once(members, Nil{})

def Laws.first_kept(members, name):
  Objects.object_first(members, name)
