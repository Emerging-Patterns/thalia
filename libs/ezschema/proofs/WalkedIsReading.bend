# proofs of laws/WalkedIsReading.bend: they are src/facts/walk.bend's, which
# publishes them
import Base
import ../laws/WalkedIsReading.bend as Laws
import ../src/facts/walk.bend as Facts

def Laws.walked_is_reading(shape, len, words, way, left, value, walked):
  Facts.walked_is_reading(shape, len, words, way, left, value, walked)

def Laws.walk_leaves_words(shape, len, words, left, got, walked):
  Facts.walk_leaves_words(shape, len, words, left, got, walked)
