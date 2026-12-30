# proofs of laws/HandlersGetOnlyWhatFits.bend
import Base
import 0xedda8ad76d1b79eddcccc14afc591055/src/facts/defs/reads.bend as Reads
import ../laws/HandlersGetOnlyWhatFits.bend as Laws
import ../laws/defs/Fits.bend as Defs
import ../src/input.bend as I
import ./lemmas/Declared.bend as Declared
import ./lemmas/SoundInputs.bend as SoundInputs

def Laws.does_on(_inputs, _status, _answer, _handler, _asked):
  {==}

def Laws.on_read(_inputs, _status, _answer, _handler, _path, _query, _body):
  {==}

def Laws.given_fits(
  route,
  inputs,
  answer,
  path,
  query,
  body,
  values,
  sound,
  good
):
  %good : {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx), _)
    == True{} : Bool}
  SoundInputs.given_sound(inputs, path, query, body,
    Declared.inputs_proper(route, inputs, answer, sound))

def Laws.given_told(
  route,
  inputs,
  answer,
  path,
  query,
  body,
  errors,
  sound,
  wrong
):
  %wrong : {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx), _)
    == True{} : Bool}
  SoundInputs.given_sound(inputs, path, query, body,
    Declared.inputs_proper(route, inputs, answer, sound))

def Laws.good_runs(_inputs, _status, _answer, _handler, _values):
  {==}

def Laws.wrong_stops(_inputs, _status, _answer, _handler, _errors):
  {==}

def Laws.in_order(
  _place,
  _name,
  _says,
  _presence,
  _shape,
  _more,
  _A,
  _handler,
  _value,
  _others
):
  {==}
