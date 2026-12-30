# proofs of laws/SureShapesReadBack.bend
import Base
import ../laws/SureShapesReadBack.bend as Laws
import ../src/declared.bend as Declared
import ../src/facts.bend as Facts
import ../src/facts/bools.bend as Bools
import ../src/facts/sure.bend as SureFacts
import ../src/sure.bend as Sure

def Laws.sure_back(shape, value, way, sure):
  Facts.sure_back(shape, value, way, sure)

def Laws.free_fits(shape, values, free):
  SureFacts.free_fits(shape, values, free)

def Laws.sure_proper(shape, sure):
  Bools.left(Declared.proper(shape), Sure.free(shape), sure)
