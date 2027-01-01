# proofs of laws/OnlyAuthorizationIsHandedOn.bend
import Base
import ezhttp@0.62.0.0/src/http.bend as Http
import ../laws/OnlyAuthorizationIsHandedOn.bend as Laws
import ../src/step.bend as Step

def Laws.authorization_is_handed_on(name, value, rest, yes):
  %Equal.sym(Bool, String.eq(String.to_lower(name), "authorization"), True{}, yes)
    : {Step.credentials.at(_, name, value, Step.credentials(rest))
      == Http.H{name, value} <> Step.credentials(rest) : List<&2, Http.Header>}
  {==}

def Laws.another_field_is_not(name, value, rest, no):
  %Equal.sym(Bool, String.eq(String.to_lower(name), "authorization"), False{}, no)
    : {Step.credentials.at(_, name, value, Step.credentials(rest))
      == Step.credentials(rest) : List<&2, Http.Header>}
  {==}
