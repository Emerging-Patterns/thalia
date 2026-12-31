# proofs of laws/RepliesFitTheirStatus.bend
import Base
import ezjson@1.15.0.0/main.bend as Json
import ezhttp@0.62.0.0/src/http.bend as Http
import ../laws/RepliesFitTheirStatus.bend as Laws
import ../src/declared.bend as Declared
import ../src/route.bend as R

def Laws.body_sent(status, body, final, has):
  %Equal.sym(Bool, Declared.bodiless(status), False{}, has) :
    {R.written(_, Declared.is_status(status), status, body) == Http.Reply{status,
      [Http.H{"content-type", "application/json"}], Json.print(body)}
      : Http.Reply}
  %Equal.sym(Bool, Declared.is_status(status), True{}, final) :
    {R.written(False{}, _, status, body) == Http.Reply{status,
      [Http.H{"content-type", "application/json"}], Json.print(body)}
      : Http.Reply}
  {==}

def Laws.no_body_sent(status, body, none):
  %Equal.sym(Bool, Declared.bodiless(status), True{}, none) :
    {R.written(_, Declared.is_status(status), status, body)
      == Http.Reply{status, [], ""} : Http.Reply}
  {==}

def Laws.no_status_sent(status, body, other, has):
  %Equal.sym(Bool, Declared.bodiless(status), False{}, has) :
    {R.written(_, Declared.is_status(status), status, body) == Http.Reply{500,
      [Http.H{"content-type", "application/json"}], Json.print(body)}
      : Http.Reply}
  %Equal.sym(Bool, Declared.is_status(status), False{}, other) :
    {R.written(False{}, _, status, body) == Http.Reply{500,
      [Http.H{"content-type", "application/json"}], Json.print(body)}
      : Http.Reply}
  {==}
