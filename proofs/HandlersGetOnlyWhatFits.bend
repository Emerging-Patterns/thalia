# proofs of laws/HandlersGetOnlyWhatFits.bend
import Base
import ezhttp@0.57.0.0/src/http.bend as Http
import 0xc5e55043351cdf0f8efa120da1a9b207/src/facts/defs/reads.bend as Reads
import ../laws/HandlersGetOnlyWhatFits.bend as Laws
import ../laws/defs/Fits.bend as Defs
import ../src/input.bend as I
import ./lemmas/Declared.bend as Declared
import ./lemmas/Media.bend as Decided
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../laws/defs/Media.bend as Media
import ../main.bend as T
import ../src/media.bend as M
import ../src/route.bend as R
import ./lemmas/SoundInputs.bend as SoundInputs

def Laws.route_runs(_verb, _path, _id, _says, _inputs, _status, _answer, _handler):
  {==}

def Laws.on_read(
  inputs,
  status,
  answer,
  handler,
  path,
  query,
  headers,
  len,
  words,
  read
):
  %Equal.sym(List<&2, Http.Header> & Bool,
    M.checked(I.body.any(inputs), len, headers), (headers, False{}),
    Equal.trans(List<&2, Http.Header> & Bool,
      M.checked(I.body.any(inputs), len, headers),
      (headers, Media.refused(inputs, len, headers)), (headers, False{}),
      Decided.same(inputs, len, headers),
      Equal.cong(Bool, List<&2, Http.Header> & Bool, x => (headers, x),
        Media.refused(inputs, len, headers), False{}, read)))
    : {T.on.checked(_, inputs, status, answer, handler, path, query,
        Bytes.Bytes{len, words})
      == T.run(inputs, status, answer, handler,
        I.given(inputs, path, query, headers, Bytes.Bytes{len, words}))
      : IO(R.Said)}
  {==}

def Laws.given_fits(
  route,
  inputs,
  answer,
  path,
  query,
  headers,
  body,
  values,
  sound,
  good
):
  %good : {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx), _)
    == True{} : Bool}
  SoundInputs.given_sound(inputs, path, query, headers, body,
    Declared.inputs_proper(route, inputs, answer, sound))

def Laws.given_told(
  route,
  inputs,
  answer,
  path,
  query,
  headers,
  body,
  errors,
  sound,
  wrong
):
  %wrong : {Reads.sound(I.Given(inputs), xx => Defs.fit.all(inputs, xx), _)
    == True{} : Bool}
  SoundInputs.given_sound(inputs, path, query, headers, body,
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
