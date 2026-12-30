# proofs of laws/MissingFields.bend
import Base
import ../laws/MissingFields.bend as Laws
import ../src/facts.bend as Facts
import ../src/facts/cells.bend as Cells

def Laws.member_told(value, name):
  Cells.member_told(value, name)

def Laws.missing_none(shape, way, input):
  Facts.missing_none(shape, way, input)

def Laws.missing_default(shape, value, way, input, proper, fit, plain):
  Facts.missing_default(shape, value, way, input, proper, fit, plain)

def Laws.missing_told(shape, way, input):
  Facts.missing_told(shape, way, input)

def Laws.there_read(shape, value, way, input, proper, fit, plain):
  Facts.there_read(shape, value, way, input, proper, fit, plain)
