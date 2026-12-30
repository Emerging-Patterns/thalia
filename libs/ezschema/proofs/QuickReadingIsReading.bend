# proofs of laws/QuickReadingIsReading.bend
import Base
import ../laws/QuickReadingIsReading.bend as Laws
import ../src/facts.bend as Facts
import ../src/facts/quick.bend as QuickFacts
import ../src/facts/reads.bend as Reads

def Laws.field_same(presence, shape, way, got, input):
  Facts.quick_field(presence, shape, way, got, input)

# what is read quickly says it, and what says it is read
def Laws.read_same(shape, ats, values, quick):
  Reads.reads_good(shape, ats, values,
    QuickFacts.quick_reads(shape, ats, values, quick))

def Laws.value_same(shape, way, json):
  Facts.quick_value(shape, way, json)
