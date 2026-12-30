# proofs of laws/OnlyJsonIsSent.bend
import Base
import ezjson@1.13.0.0/main.bend as Json
import ezjson@1.13.0.0/src/value.bend as Value
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/number.bend as N
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/shape.bend as S
import 0x4135a3d323f1dfdc301c136c40b9e4c5/src/facts/bools.bend as Bools
import ../laws/OnlyJsonIsSent.bend as Laws
import ../main.bend as T
import ../src/declared.bend as Declared
import ../src/value.bend as V
import ./lemmas/Declared.bend as Sound
import ./lemmas/Written.bend as Written

def Laws.no_value_refused(status, answer, value, none):
  (Written.refused(status, answer, value, V.loose(answer), {==}, none), {==})

def Laws.leaves(_flag, _txt, _size):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def Laws.containers(_chain):
  ({==}, {==})

def Laws.chains(_key, _size, _head, _tail):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def Laws.cells_are_none(_key, _size, _head, _tail):
  ({==}, ({==}, ({==}, {==})))

def Laws.defaults_judged(path, inputs, answer, sound):
  (Sound.all_hold(Declared.checks(path, inputs, answer), 19n, sound),
    Sound.all_hold(Declared.checks(path, inputs, answer), 20n, sound))

def Laws.defaults_found(_place, _name, _says, _default, _of, _rest, _more):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))

def Laws.loose_shapes(_name, _says, _of, _rest, _presence, _default):
  ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
