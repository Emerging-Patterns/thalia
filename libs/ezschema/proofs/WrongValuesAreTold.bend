# proofs of laws/WrongValuesAreTold.bend
import Base
import ../laws/WrongValuesAreTold.bend as Laws
import ../src/facts.bend as Facts

def Laws.wrong_told(shape, ats, errors, proper, wrong):
  Facts.wrong_told(shape, ats, errors, proper, wrong)

def Laws.both_told(_A, _B, _one, _two):
  {==}
