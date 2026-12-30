# proofs of laws/WrongValuesAreTold.bend
import Base
import ../laws/WrongValuesAreTold.bend as Laws
import ../laws/defs/Reads.bend as Defs
import ../src/shape.bend as S
import ./lemmas/SoundValues.bend as SoundValues

def Laws.wrong_told(shape, ats, errors, proper, wrong):
  %wrong : {Defs.sound(List<&2, S.Of(shape)>,
    xx => SoundValues.all_fit(ats, shape, xx), _) == True{} : Bool}
  SoundValues.read_sound(shape, ats, proper)

def Laws.both_told(_A, _B, _one, _two):
  {==}
