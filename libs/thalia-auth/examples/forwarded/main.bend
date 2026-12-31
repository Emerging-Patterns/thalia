# A small notes app whose users are another service's: a proxy asks Authelia
# about each request and names who asks in `Remote-User` and `Remote-Groups`.
# Only that proxy may reach it, see ../../docs/reference.md. The port to listen
# on may be given.
import Base
import ezhttp@0.61.0.0/main.bend as Http
import ezhttp@0.61.0.0/src/http.bend as Msg
import ezhttp@0.61.0.0/src/server.bend as Server
import ../../../../main.bend as T

# who asks
type User is Data:
  User{name: String, groups: List<&2, String>}

# the user the proxy names, its groups split at the commas
def user(name: String, groups: Maybe<&2, String>) -> User:
  User{name, String.split(Maybe.default(&2, String, groups, ""), ',')}

# the user, or a refusal for one who is not in the group
def admin.only(is_admin: Bool, who: User) -> T.Reply<User>:
  match is_admin:
    case True{}:
      T.Ok{who}
    case False{}:
      T.No{403, "Admins only."}

# the same, by the user's groups: each name as a whole, letter for letter
def admin.of(who: User) -> T.Reply<User>:
  User{name, +groups} = who
  admin.only(List.contains(~String, ~String.eq, groups, "admins"),
    User{name, groups})

# the headers the proxy sets. An empty name is no name, and a header that comes
# twice is refused
def headers() -> List<&2, T.Input()>:
  [T.header(T.field("Remote-User", T.text.between(1, 200))),
    T.header(T.optional("Remote-Groups", "", T.text()))]

# whoever is signed in
def signed_in() -> T.Needs<User>:
  T.Needs{headers(), (401, "Not signed in."), [],
    name => groups => IO.pure(T.Reply<User>, T.Ok{user(name, groups)})}

# whoever is signed in and an admin
def an_admin() -> T.Needs<User>:
  T.Needs{headers(), (401, "Not signed in."), [(403, "Admins only.")],
    name => groups => IO.pure(T.Reply<User>, admin.of(user(name, groups)))}

# the name of who asks
def me(who: User) -> IO(T.Reply<String>):
  User{name, _} = who
  IO.pure(T.Reply<String>, T.Ok{name})

# the notes of who asks
def notes(who: User) -> IO(T.Reply<List<&2, String>>):
  User{name, _} = who
  IO.pure(T.Reply<List<&2, String>>, T.Ok{["a note of " ++ name]})

# every route
def routes() -> List<&1, T.Route()>:
  [T.route_for(User, signed_in(), "GET", "/me", "me", "Who you are.", [], 200,
      T.text(), who => me(who)),
    T.route_for(User, signed_in(), "GET", "/notes", "notes", "Your notes.", [],
      200, T.list(T.text()), who => notes(who)),
    T.route_for(User, an_admin(), "GET", "/admin", "admin", "For admins.", [],
      200, T.text(), who => me(who))]

# one request, from ezhttp's server
def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve("notes", "1.0.0", routes(), method, target, headers, body),
    Server.server.text)

# the port to serve on, 8000 unless one is given
def port(args: List<String>) -> U32:
  match args:
    case _prog <> given <> _more:
      Maybe.default(&2, U32, U32.read(given), 8000)
    case _:
      8000

# serve on 127.0.0.1 until stopped
@unsafe def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(),
    args => Http.http.serve_forever_octets(~Unit, ~handle, Unit{}, "127.0.0.1",
      port(args), 0, 60000))
