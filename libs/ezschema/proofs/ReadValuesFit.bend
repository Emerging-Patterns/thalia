# proofs of laws/ReadValuesFit.bend
import Base
import ../laws/ReadValuesFit.bend as Laws
import ../laws/defs/Results.bend as Results
import ../main.bend as E
import ../src/shape.bend as S
import ../src/check.bend as Check
import ../src/facts.bend as Facts
import ../src/facts/defs/reads.bend as Reads
import ../src/facts/defs/values.bend as Values
import ../src/quick.bend as Quick
import ../src/facts/sound.bend as Sound
import ../src/facts/sound_values.bend as SoundValues

def Laws.read_fits(shape, ats, values, proper, good):
  Facts.read_fits(shape, ats, values, proper, good)

def Laws.read_all(shape, ats, values, proper, good):
  Facts.read_all(shape, ats, values, proper, good)

# what is so of what was read is so of what `read` gives
law done_sound:
  for +shape: S.Shape
  for +got: Check.Read<S.Of(shape)>
  for +hh: {Reads.sound(S.Of(shape), xx => Values.fit(shape, [xx]), got)
    == True{} : Bool}
  {Results.fits_or_told(shape, E.read.done(S.Of(shape), got)) == True{} : Bool}

def done_sound(shape, got, hh):
  match got:
    case Check.Good{_}:
      hh
    case Check.Wrong{_}:
      hh

def Laws.read_sound(shape, value, proper):
  +at = {Check.At{Nil{}, value} : Check.At}
  %Equal.sym(Check.Read<S.Of(shape)>, Quick.value(shape, Nil{}, value),
    Check.first(S.Of(shape), Check.read(shape, [at])),
    Facts.quick_value(shape, Nil{}, value)) :
    {Results.fits_or_told(shape, E.read.done(S.Of(shape), _)) == True{} : Bool}
  done_sound(shape, Check.first(S.Of(shape), Check.read(shape, [at])),
    Sound.first_sound(S.Of(shape), xx => Values.fit(shape, [xx]),
      xs => Values.fit(shape, xs), at, Check.read(shape, [at]),
      SoundValues.read_sound(shape, [at], proper), _xx => ee => ee))
