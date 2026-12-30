# proofs of laws/ReadValuesFit.bend
import Base
import ../laws/ReadValuesFit.bend as Laws
import ../laws/defs/Reads.bend as Defs
import ../laws/defs/Values.bend as Values
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/declared.bend as Declared
import ./lemmas/Bools.bend as Bools
import ./lemmas/SoundValues.bend as SoundValues

# what is read fits, and is all there is
law read_whole:
  for +shape: S.Shape
  for +ats: List<&2, Check.At>
  for +values: List<&2, S.Of(shape)>
  for +proper: {Declared.proper(shape) == True{} : Bool}
  for +good: {Check.read(shape, ats) == Check.Good{values}
    : Check.Read<List<&2, S.Of(shape)>>}
  {SoundValues.all_fit(ats, shape, values) == True{} : Bool}

def read_whole(shape, ats, values, proper, good):
  %good : {Defs.sound(List<&2, S.Of(shape)>,
    xx => SoundValues.all_fit(ats, shape, xx), _) == True{} : Bool}
  SoundValues.read_sound(shape, ats, proper)

def Laws.read_fits(shape, ats, values, proper, good):
  Bools.right(Defs.as_many(S.Of(shape), ats, values),
    Values.fit(shape, values), read_whole(shape, ats, values, proper, good))

def Laws.read_all(shape, ats, values, proper, good):
  Bools.left(Defs.as_many(S.Of(shape), ats, values),
    Values.fit(shape, values), read_whole(shape, ats, values, proper, good))
