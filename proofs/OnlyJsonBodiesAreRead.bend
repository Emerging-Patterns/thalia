# proofs of laws/OnlyJsonBodiesAreRead.bend
import Base
import ezhttp@0.51.0.0/src/http.bend as Http
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezjson@1.14.0.0/main.bend as Json
import ../laws/OnlyJsonBodiesAreRead.bend as Laws
import ../laws/defs/Media.bend as Defs
import ../main.bend as T
import ../src/input.bend as I
import ../src/media.bend as M
import ../src/route.bend as R
import ./lemmas/Media.bend as Media

def Laws.refused(
  inputs,
  status,
  answer,
  handler,
  path,
  query,
  headers,
  len,
  words,
  bad
):
  %Equal.sym(List<&2, Http.Header> & Bool,
    M.checked(I.body.any(inputs), len, headers), (headers, True{}),
    Equal.trans(List<&2, Http.Header> & Bool,
      M.checked(I.body.any(inputs), len, headers),
      (headers, Defs.refused(inputs, len, headers)), (headers, True{}),
      Media.same(inputs, len, headers),
      Equal.cong(Bool, List<&2, Http.Header> & Bool, x => (headers, x),
        Defs.refused(inputs, len, headers), True{}, bad)))
    : {T.on.checked(_, inputs, status, answer, handler, path, query,
        Bytes.Bytes{len, words})
      == IO.pure(R.Said, R.Said{415, R.detail(Json.str(
          "Send the body with Content-Type: application/json"))})
      : IO(R.Said)}
  {==}

# an `and` with what holds
law and_true:
  for +one: Bool
  {Bool.and(one, True{}) == one : Bool}

def and_true(one):
  match one:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.one_field(value):
  and_true(Defs.is_json(Defs.essence(value)))

# what comes before the parameters is the same with them after it
law before_parameters:
  for +value: String
  for +parameters: String
  {Defs.type_part(value ++ ";" ++ parameters) == Defs.type_part(value) : String}

# by the characters
def before_parameters(value, parameters):
  match value:
    case SNil{}:
      {==}
    case SCon{+char, +more}:
      Equal.cong(String, String,
        x => Bool.pick(String, Char.is_eq(char, ';'), "", SCon{char, x}),
        Defs.type_part(more ++ ";" ++ parameters), Defs.type_part(more),
        before_parameters(more, parameters))

def Laws.parameters_ignored(value, parameters):
  %Equal.sym(String, Defs.type_part(value ++ ";" ++ parameters),
    Defs.type_part(value), before_parameters(value, parameters)) :
    {String.to_lower(String.reverse(Defs.from_first(String.reverse(
      Defs.from_first(_))))) == Defs.essence(value) : String}
  {==}

def Laws.none_refused(headers, none):
  %Equal.sym(List<&2, String>, Defs.types(headers), Nil{}, none) :
    {Defs.names_json(_) == False{} : Bool}
  {==}
