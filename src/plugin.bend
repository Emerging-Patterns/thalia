# What goes around the answering of a request: a plugin sees the request before
# it is answered and the reply before it is sent. What isn't primary to an API
# of routes is one, in a package of its own.
import Base
import ezhttp@0.48.0.0/src/http.bend as Http

# what a plugin does with a request, given what answers it. That can be asked
# once: for the reply, to hand it on as it is or changed, or not at all, to
# answer in its place. The request's body is left empty, as only the route that
# answers reads it. A plugin needs nothing of thalia's to be one
def Plugin() -> Type:
  Http.Request -> (Unit -> IO(Http.Reply)) -> IO(Http.Reply)

# what these plugins do with a request, the first one outermost
def around(
  plugins: List<&1, Plugin()>,
  +asked: Http.Request,
  answer: Unit -> IO(Http.Reply)
) -> IO(Http.Reply):
  match plugins:
    case Nil{}:
      answer(Unit{})
    case Con{plugin, more}:
      plugin(asked)(_u => around(more, asked, answer))
