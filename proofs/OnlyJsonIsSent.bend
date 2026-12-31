# proofs of laws/OnlyJsonIsSent.bend
import Base
import ezjson@1.14.0.0/main.bend as Json
import ezjson@1.14.0.0/src/value.bend as Value
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/number.bend as N
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/shape.bend as S
import 0xc0d6fb9a85190e01ca45930f6c0d39dc/src/facts/bools.bend as Bools
import ./lemmas/Answered.bend as Answered
import ../laws/OnlyJsonIsSent.bend as Laws
import ../main.bend as T
import ../src/declared.bend as Declared
import ../src/value.bend as V
import ./lemmas/Declared.bend as Sound
import ./lemmas/Written.bend as Written
import ./lemmas/Fine.bend as Fine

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
  (Sound.all_hold(Declared.checks(path, inputs, answer), 19n,
    Fine.listed(path, inputs, answer, sound)),
    Sound.all_hold(Declared.checks(path, inputs, answer), 20n,
    Fine.listed(path, inputs, answer, sound)))

def Laws.defaults_found(_place, _name, _says, _default, _of, _rest, _more):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))

def Laws.loose_shapes(_name, _says, _of, _rest, _presence, default):
  +same = {Answered.is_value_same(default, V.Whole{}, True{})
    : {V.is_value.loop(default, V.Whole{}, True{}) == V.is_value(default, V.Whole{}) : Bool}}
  (same, (same, ({==}, ({==}, ({==}, {==})))))
