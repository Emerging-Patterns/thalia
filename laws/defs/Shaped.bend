# A reply without its body, to say that two differ in nothing else.
import Base
import ezhttp@0.62.0.0/src/http.bend as Http

# the reply with its body emptied
def bare(reply: Http.Reply) -> Http.Reply:
  match reply:
    case Http.Reply{status, headers, _}:
      Http.Reply{status, headers, ""}
    case Http.Torn{why}:
      Http.Torn{why}
