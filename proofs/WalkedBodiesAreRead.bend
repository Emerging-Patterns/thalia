# proofs of laws/WalkedBodiesAreRead.bend
import Base
import ../laws/WalkedBodiesAreRead.bend as Laws
import ./lemmas/WalkedGiven.bend as Walked

def Laws.given_as_read(inputs, path, query, headers, octets):
  Walked.given_same(inputs, path, query, headers, octets)
