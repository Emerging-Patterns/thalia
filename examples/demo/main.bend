# examples/demo: an API of eight routes, with an input in each place a request
# has one: the path, the query, the headers and the body.
#
#   demo [PORT]    serve on 127.0.0.1:PORT, 8000 when it is absent
#
#   GET  /echo/{text}   the text back, as many times as asked
#   GET  /count         the numbers from 1 on, or the even or odd ones
#   GET  /less          whether one whole number is less than another
#   GET  /language      the language that the client asks for
#   POST /divide        one whole number by another, 400 when that is 0
#   PUT, PATCH and DELETE /greeting/{name}
#                       a greeting of a name said, changed and taken back
import Base
import ezhttp@0.61.0.0/main.bend as Http
import ezhttp@0.61.0.0/src/http.bend as Msg
import ezhttp@0.61.0.0/src/server.bend as Server
import ../../main.bend as T

# --- echo ---

# a text and how long it is
def echoed() -> T.Shape():
  T.named("Echo", T.record([
    T.field("text", T.text()),
    T.needed("length", "in characters", T.whole())]))

# a text and its length
def measured(+text: String) -> T.Of(echoed()):
  T.make(echoed())("text", text, "length", U32.from_nat(String.length(text)))

# the text back
def echo(+text: String, +times: U32) -> IO(T.Reply<T.Of(echoed())>):
  IO.pure(T.Reply<T.Of(echoed())>,
    T.Ok{measured(String.repeat(text, U32.to_nat(times)))})

# --- count ---

# whether a number is of this kind, any when none is asked for
def is_kind(+number: U32, kind: Maybe<&2, String>) -> Bool:
  match kind:
    case None{}:
      True{}
    case Some{kind}:
      Bool.xor(String.eq(kind, "odd"), U32.is_zero(U32.mod(number, 2)))

# the numbers of this kind up to one, before these
def up_to(
  last: Nat,
  +kind: Maybe<&2, String>,
  +more: List<&2, U32>
) -> List<&2, U32>:
  match last:
    case 0n:
      more
    case 1n+ +less:
      +number = U32.inc(U32.from_nat(less))
      up_to(less, kind,
        Bool.pick(List<&2, U32>, is_kind(number, kind), number <> more, more))

# the numbers from 1 on
def count(
  +to: U32,
  +only: Maybe<&2, String>
) -> IO(T.Reply<List<&2, U32>>):
  IO.pure(T.Reply<List<&2, U32>>, T.Ok{up_to(U32.to_nat(to), only, [])})

# --- less ---

# whether `a` is less than `b`
def less(+a: T.Int(), +b: T.Int()) -> IO(T.Reply<Bool>):
  IO.pure(T.Reply<Bool>, T.Ok{T.is_less(a, b)})

# --- language ---

# the language that was asked for, said on the answer too
def language(+wanted: String) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>,
    T.with_headers(String, [("Content-Language", wanted)], T.Ok{wanted}))

# --- theme ---

# the theme the request's cookie asks for
def theme(+name: String) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{name})

# keeps a theme in a cookie
def keep(+name: String) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.with_headers(String,
    [("Set-Cookie", "theme=" ++ name ++ "; Path=/; Secure; SameSite=Lax")],
    T.Ok{name}))

# --- divide ---

# how often one number is in another, and what is left
def quotient() -> T.Shape():
  T.named("Quotient", T.record([
    T.field("times", T.whole()),
    T.field("rest", T.whole())]))

# `a` by `b`, unless that is 0
def divided(+a: U32, +b: U32, none: Bool) -> T.Reply<T.Of(quotient())>:
  match none:
    case True{}:
      T.with_headers(T.Of(quotient()), [("Cache-Control", "no-store")],
        T.No{400, "b is 0"})
    case False{}:
      T.Ok{T.make(quotient())("times", U32.div(a, b), "rest", U32.mod(a, b))}

# `a` by `b`
def divide(+a: U32, +b: U32) -> IO(T.Reply<T.Of(quotient())>):
  IO.pure(T.Reply<T.Of(quotient())>, divided(a, b, U32.is_zero(b)))

# --- greeting ---

# a greeting of this name
def greeted(+name: String, +word: String) -> IO(T.Reply<String>):
  IO.pure(T.Reply<String>, T.Ok{word ++ " " ++ name})

# how a greeting is said: a member it doesn't have is refused
def voice() -> T.Shape():
  T.record.strict([T.field("loud", T.flag())])

# the word, louder when that is asked for
def said(word: String, voice: Maybe<&2, T.Of(voice())>) -> String:
  match voice:
    case Some{Tuple{True{}, _}}:
      word ++ "!"
    case _:
      word

# one with another word, when one is given
def regreeted(
  +name: String,
  +word: Maybe<&2, String>,
  +voice: Maybe<&2, T.Of(voice())>
) -> IO(T.Reply<String>):
  greeted(name, said(Maybe.default(&2, String, word, "hello"), voice))

# none any more, which is answered 204
def ungreeted(+_name: String) -> IO(T.Reply<Unit>):
  IO.pure(T.Reply<Unit>, T.Ok{Unit{}})

# the path input of the greeting's routes
def name() -> T.Input():
  T.path(T.field("name", T.text()))

# --- the API ---

# every route: its path, its name for programs, what it says to people, its
# inputs, its answer and its handler, which takes the inputs in that order
def routes() -> List<&1, T.Route()>:
  [T.get("/echo/{text}", "echo", "The text back.",
      [T.path(T.field("text", T.text())),
        T.query(T.or("times", "how many times", T.between(1, 10), 1))],
      echoed(), echo),
    T.get("/count", "count", "The numbers from 1 on.",
      [T.query(T.needed("to", "the last one", T.between(0, 100))),
        T.query(T.optional("only", "all when missing",
          T.one_of(["even", "odd"])))],
      T.list(T.whole()), count),
    T.get("/less", "less", "Whether a is less than b.",
      [T.query(T.field("a", T.integer())), T.query(T.field("b", T.integer()))],
      T.flag(), less),
    T.sends([(200, "Content-Language", "The language of the answer.")],
      T.get("/language", "language", "The language that is asked for.",
        [T.header(T.or("Accept-Language", "", T.text(), "en"))], T.text(),
        language)),
    T.get("/theme", "theme", "The theme of the cookie.",
      [T.cookie(T.or("theme", "", T.one_of(["light", "dark"]), "light"))],
      T.text(), theme),
    T.sends([(200, "Set-Cookie", "The theme, for later requests.")],
      T.put("/theme", "keep_theme", "Keeps a theme.",
        [T.body(T.field("theme", T.one_of(["light", "dark"])))], T.text(),
        keep)),
    T.sends([(400, "Cache-Control", "no-store: don't keep a refusal.")],
      T.refuses([(400, "b is 0.")],
        T.post("/divide", "divide", "a by b.",
          [T.body(T.field("a", T.whole())), T.body(T.field("b", T.whole()))],
          quotient(), divide))),
    T.put("/greeting/{name}", "greet", "A greeting of a name.",
      [name(), T.body(T.field("word", T.text()))], T.text(), greeted),
    T.patch("/greeting/{name}", "regreet", "Another word for it.",
      [name(), T.body(T.omittable("word", "hello when missing", T.text())),
        T.body(T.optional("voice", "how to say it", voice()))],
      T.text(), regreeted),
    T.delete("/greeting/{name}", "ungreet", "No greeting any more.", [name()],
      ungreeted)]

# one request, by ezhttp's server
def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, target, headers, body} = req
  IO.bind(Msg.Reply, Server.Answer,
    T.serve("demo", "1.0.0", routes(), method, target, headers, body),
    Server.server.text)

# the port to serve on, 8000 unless one is given
def port(args: List<String>) -> U32:
  match args:
    case _prog <> given <> _more:
      Maybe.default(&2, U32, U32.read(given), 8000)
    case _:
      8000

# serve until stopped
@unsafe def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(),
    args => Http.http.serve_forever_octets(~Unit, ~handle, Unit{}, "127.0.0.1",
      port(args), 0, 60000))
