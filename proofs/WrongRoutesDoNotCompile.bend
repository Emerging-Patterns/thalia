# proofs of laws/WrongRoutesDoNotCompile.bend
import Base
import ../laws/WrongRoutesDoNotCompile.bend as Laws
import ../src/declared.bend as Declared
import ./lemmas/Declared.bend as Sound

def Laws.right_handler(_inputs, _answer):
  {==}

def Laws.wrong_handler(_inputs, _answer, _why):
  {==}

def Laws.nothing_is_wrong(_why, none):
  match none:

def Laws.path_right(path, inputs, answer, sound):
  (Sound.all_hold(Declared.checks(path, inputs, answer), 0n, sound),
    Sound.all_hold(Declared.checks(path, inputs, answer), 1n, sound))

def Laws.names_right(path, inputs, answer, sound):
  (Sound.all_hold(Declared.checks(path, inputs, answer), 2n, sound),
    (Sound.all_hold(Declared.checks(path, inputs, answer), 3n, sound),
      (Sound.all_hold(Declared.checks(path, inputs, answer), 4n, sound),
        (Sound.all_hold(Declared.checks(path, inputs, answer), 5n, sound),
          Sound.all_hold(Declared.checks(path, inputs, answer), 6n, sound)))))

def Laws.records_right(path, inputs, answer, sound):
  (Sound.all_hold(Declared.checks(path, inputs, answer), 7n, sound),
    Sound.all_hold(Declared.checks(path, inputs, answer), 8n, sound))
