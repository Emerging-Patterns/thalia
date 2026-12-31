#!/usr/bin/env bash
# What the compiler says of a record filled wrong and of a route declared
# wrong: the reason has to be in it.
set -euo pipefail
cd "$(dirname "$0")/.."
one=$(mktemp -p . uncompiled-XXXXXX.bend)
trap 'rm -f "$one"' EXIT
says() {
  {
    echo 'import Base'
    echo 'import ./main.bend as T'
    echo 'import ezjson@1.15.0.0/main.bend as Json'
    echo 'import ezjson@1.15.0.0/src/value.bend as Value'
    echo 'def pair() -> T.Shape():'
    echo '  T.record([T.field("a", T.text()), T.field("b", T.text())])'
    echo 'def back(+text: String) -> IO(T.Reply<String>):'
    echo '  IO.pure(T.Reply<String>, T.Ok{text})'
    cat
  } > "$one"
  got=$(bend "$one" --check-only 2>&1 || true)
  grep -qF "$1" <<< "$got" || { echo "$got"; echo "not said: $1" >&2; exit 1; }
}
says 'ALL PROOFS CHECK' <<'EOF'
def one() -> T.Of(pair()):
  T.make(pair())("a", "1", "b", "2")
def two() -> T.Route():
  T.get("/echo/{text}", "echo", "", [T.path(T.field("text", T.text()))], T.text(), back)
EOF
says 'ALL PROOFS CHECK' <<'EOF'
def any(+verb: String) -> T.Route():
  T.route(verb, "/any", "any", "", [], 200, T.text(), back("ran"))
def star() -> T.Route():
  T.route("OPTIONS", "*", "star", "", [], 200, T.text(), back("ran"))
def listed(+texts: List<&2, String>) -> IO(T.Reply<String>):
  back("ran")
def heard(+texts: Maybe<&2, List<&2, U32>>) -> IO(T.Reply<String>):
  back("ran")
def one() -> T.Route():
  T.get("/", "listed", "", [T.query(T.field("q", T.list(T.text())))], T.text(), listed)
def two() -> T.Route():
  T.get("/", "heard", "", [T.header(T.field("h", T.nullable(T.list(T.whole()))))], T.text(), heard)
EOF
says 'TheNextFieldIs<"a", "b">' <<'EOF'
def one() -> T.Of(pair()):
  T.make(pair())("b", "2", "a", "1")
EOF
says 'Next(String.eq(given, "b")' <<'EOF'
def one() -> T.Of(pair()):
  T.make(pair())("a", "1")
EOF
says 'a {name} in the path has no path input' <<'EOF'
def one() -> T.Route():
  T.get("/echo/{words}", "echo", "", [T.path(T.field("text", T.text()))], T.text(), back)
EOF
says 'expected : @+value:U32' <<'EOF'
def one() -> T.Route():
  T.get("/echo/{text}", "echo", "", [T.path(T.field("text", T.whole()))], T.text(), back)
EOF
says 'two header inputs have the same name' <<'EOF'
def two(+one: String, +other: String) -> IO(T.Reply<String>):
  back(String.append(one, other))
def one() -> T.Route():
  T.get("/", "echo", "", [T.header(T.field("X-Key", T.text())),
    T.header(T.field("x-key", T.text()))], T.text(), two)
EOF
# headers that a route declares of its answers
for name in '' 'X Y' 'X:' 'é' Content-Type CONTENT-LENGTH transfer-encoding \
  Connection keep-alive Upgrade TE trailer; do
  says "a header's name is no token, or is thalia's" <<EOF
def one() -> T.Route():
  T.sends([(200, "$name", "")], T.get("/", "echo", "", [], T.text(), back("ran")))
EOF
done
for status in 0 100 199 600; do
  says 'a header is declared under a status that is none' <<EOF
def one() -> T.Route():
  T.sends([($status, "X-A", "")], T.get("/", "echo", "", [], T.text(), back("ran")))
EOF
done
says 'a header is declared twice under one status' <<'EOF'
def one() -> T.Route():
  T.sends([(200, "X-A", ""), (200, "x-a", "")],
    T.get("/", "echo", "", [], T.text(), back("ran")))
EOF
says 'a header is declared twice under one status' <<'EOF'
def one() -> T.Route():
  T.sends([(200, "X-A", "")], T.sends([(200, "x-a", "")],
    T.get("/", "echo", "", [], T.text(), back("ran"))))
EOF
says 'ALL PROOFS CHECK' <<'EOF'
def one() -> T.Route():
  T.sends([(200, "Set-Cookie", ""), (429, "set-cookie", "")],
    T.refuses([(429, "")], T.get("/", "echo", "", [], T.text(), back("ran"))))
def two() -> T.Route():
  T.refuses([(429, "")], T.sends([(429, "Retry-After", "")],
    T.get("/", "echo", "", [], T.text(), back("ran"))))
EOF
says 'the path does not start with a /' <<'EOF'
def one() -> T.Route():
  T.get("echo", "echo", "", [], T.text(), back("ran"))
EOF
says '/openapi.json is where the document is' <<'EOF'
def one() -> T.Route():
  T.get("/openapi.json", "echo", "", [], T.text(), back("ran"))
EOF
for path in '/a{b' '/{a}.json'; do
  says 'a brace in the path is not around the whole name' <<EOF
def one() -> T.Route():
  T.get("$path", "echo", "", [], T.text(), back("ran"))
EOF
done
for name in '' 'a}{b'; do
  says 'a brace in the path is not around the whole name' <<EOF
def one() -> T.Route():
  T.get("/{$name}", "echo", "", [T.path(T.field("$name", T.text()))], T.text(), back)
EOF
done
for name in 'a?' 'a#' 'a:b' 'a!' 'a['; do
  says "a path input has a ?, #, :, ! or [ in its name" <<EOF
def one() -> T.Route():
  T.get("/{$name}", "echo", "", [T.path(T.field("$name", T.text()))], T.text(), back)
EOF
done
for name in ValidationError HTTPValidationError HTTPRefusal; do
  says "are the document's own shapes" <<EOF
def none() -> IO(T.Reply<List<&2, String>>):
  IO.pure(T.Reply<List<&2, String>>, T.Ok{[]})
def one() -> T.Route():
  T.get("/", "echo", "", [], T.list(T.named("$name", T.text())), none())
EOF
done
# a wrong handler is said before a wrong declaration, and either stops it
says 'observed : @-R:Type -> @k:(@_:T.Reply<String>' <<'EOF'
def one() -> T.Route():
  T.get("/", "echo", "", [], T.list(T.named("HTTPRefusal", T.text())), back("ran"))
EOF
says "are the document's own shapes" <<'EOF'
def one() -> T.Route():
  T.get("/", "echo", "", [T.query(T.field("t", T.named("ValidationError", T.text())))], T.text(), back)
EOF
for name in '' 'My Item' 'a/b' 'é'; do
  says "a shape's name is empty or has more than" <<EOF
def one() -> T.Route():
  T.get("/", "echo", "", [], T.named("$name", T.text()), back("ran"))
EOF
done
says 'ALL PROOFS CHECK' <<'EOF'
def one() -> T.Route():
  T.get("/", "echo", "", [], T.named("Az09._-", T.text()), back("ran"))
EOF
for status in 0 99 100 101 199 600 700; do
  says 'the status is not one that ends an exchange' <<EOF
def one() -> T.Route():
  T.route("GET", "/", "echo", "", [], $status, T.text(), back("ran"))
EOF
done
says 'ALL PROOFS CHECK' <<'EOF'
def low() -> T.Route():
  T.route("GET", "/a", "a", "", [], 200, T.text(), back("ran"))
def none() -> T.Route():
  T.route("DELETE", "/a", "n", "", [], 204, T.text(), back("ran"))
def high() -> T.Route():
  T.route("GET", "/b", "b", "", [], 599, T.text(), back("ran"))
EOF
says 'a path input is optional or has a default' <<'EOF'
def two(+given: Maybe<&2, String>) -> IO(T.Reply<String>):
  back("ran")
def one() -> T.Route():
  T.get("/{t}", "echo", "", [T.path(T.optional("t", "", T.text()))], T.text(), two)
EOF
says 'a path input is optional or has a default' <<'EOF'
def two(+given: String) -> IO(T.Reply<String>):
  back("ran")
def one() -> T.Route():
  T.get("/{t}", "echo", "", [T.path(T.or("t", "", T.text(), "d"))], T.text(), two)
EOF
says 'a path input is a list or a record' <<'EOF'
def two(+given: List<&2, String>) -> IO(T.Reply<String>):
  back("ran")
def one() -> T.Route():
  T.get("/{t}", "echo", "", [T.path(T.field("t", T.list(T.text())))], T.text(), two)
EOF
says 'a query input is a record or a list of lists or records' <<'EOF'
def two(+given: T.Of(pair())) -> IO(T.Reply<String>):
  back("ran")
def one() -> T.Route():
  T.get("/", "echo", "", [T.query(T.field("t", pair()))], T.text(), two)
EOF
says 'a header input is a record or a list of lists or records' <<'EOF'
def two(+given: List<&2, List<&2, String>>) -> IO(T.Reply<String>):
  back("ran")
def one() -> T.Route():
  T.get("/", "echo", "", [T.header(T.field("t", T.list(T.list(T.text()))))], T.text(), two)
EOF
# a default of an `any` has to be a JSON value, and one the compiler can see
says 'ALL PROOFS CHECK' <<'EOF2'
def two(+given: T.Of(T.any())) -> IO(T.Reply<String>):
  back("ran")
def one() -> T.Route():
  T.get("/", "echo", "", [T.query(T.or("x", "", T.any(), Json.obj([("a", Json.num("-1.5e3"))])))], T.text(), two)
def number(+given: U32) -> IO(T.Reply<String>):
  back("ran")
def with(+n: U32) -> T.Route():
  T.get("/", "echo", "", [T.query(T.or("x", "", T.whole(), n))], T.text(), number)
EOF2
says 'a default of an input is no JSON value' <<'EOF2'
def two(+given: T.Of(T.any())) -> IO(T.Reply<String>):
  back("ran")
def one() -> T.Route():
  T.get("/", "echo", "", [T.query(T.or("x", "", T.any(), Value.JNil{}))], T.text(), two)
EOF2
says 'a default in the answer is no JSON value' <<'EOF2'
def deep() -> T.Shape():
  T.record([T.or("x", "", T.list(T.any()), [Value.JNil{}])])
def one() -> T.Route():
  T.get("/", "echo", "", [], deep(), IO.pure(T.Reply<T.Of(deep())>, T.Ok{T.make(deep())("x", [])}))
EOF2
# a route's refusals of its own, declared right and wrong
says 'ALL PROOFS CHECK' <<'EOF'
def two(+n: U32) -> T.Route():
  T.refuses([(404, "No such one."), (422, "Not so.")], T.get("/a", "a", "", [], T.text(), back("ran")))
def all() -> List<&1, T.Route()>:
  [T.refuses([(409, "Taken.")], T.refuses([(404, "No such one.")], T.post("/{t}", "b", "", [T.path(T.field("t", T.text()))], T.text(), back))),
    T.refuses([], two(1))]
EOF
for status in 200 399 600; do
  says "a refusal's status is not 400 to 599" <<EOF
def one() -> T.Route():
  T.refuses([($status, "x")], T.get("/", "echo", "", [], T.text(), back("ran")))
EOF
done
says "a refusal has the status of the route's own answer" <<'EOF'
def one() -> T.Route():
  T.refuses([(503, "x")], T.route("GET", "/", "echo", "", [], 503, T.text(), back("ran")))
EOF
says "a refusal's status is declared twice" <<'EOF'
def one() -> List<&1, T.Route()>:
  [T.refuses([(404, "x")], T.refuses([(404, "y")], T.get("/", "echo", "", [], T.text(), back("ran"))))]
EOF
says '422 is the answer to a request' <<'EOF'
def one() -> T.Route():
  T.refuses([(422, "x")], T.get("/{t}", "echo", "", [T.path(T.field("t", T.text()))], T.text(), back))
EOF
# cookie inputs, declared right and wrong
says 'ALL PROOFS CHECK' <<'EOF'
def got(+a: String, +b: String) -> IO(T.Reply<String>):
  back(a)
def one() -> T.Route():
  T.get("/", "a", "", [T.cookie(T.field("__Host-id", T.text())), T.cookie(T.field("ID", T.text()))], T.text(), got)
EOF
for name in '' 'a b' 'a=b' 'a;b' 'é'; do
  says "a cookie input's name is empty or has a character" <<EOF
def one() -> T.Route():
  T.get("/", "a", "", [T.cookie(T.field("$name", T.text()))], T.text(), back)
EOF
done
says 'two cookie inputs have the same name' <<'EOF'
def got(+a: String, +b: String) -> IO(T.Reply<String>):
  back(a)
def one() -> T.Route():
  T.get("/", "a", "", [T.cookie(T.field("id", T.text())), T.cookie(T.field("id", T.text()))], T.text(), got)
EOF
says 'a cookie input is a record' <<'EOF'
def got(+a: T.Of(pair())) -> IO(T.Reply<String>):
  back("ran")
def one() -> T.Route():
  T.get("/", "a", "", [T.cookie(T.field("id", pair()))], T.text(), got)
EOF
# the shape of an app's errors is declared right as a route's answer is
says 'ALL PROOFS CHECK' <<'EOF'
def problem() -> T.Shape():
  T.named("Problem", T.record([T.field("status", T.whole())]))
def told(+status: U32, +why: T.Why) -> T.Of(problem()):
  T.make(problem())("status", status)
def errors() -> T.Errors():
  T.errors(problem(), told)
EOF
for name in ValidationError HTTPValidationError HTTPRefusal; do
  says "are the document's own shapes" <<EOF
def problem() -> T.Shape():
  T.named("$name", T.record([T.field("status", T.whole())]))
def told(+status: U32, +why: T.Why) -> T.Of(problem()):
  T.make(problem())("status", status)
def errors() -> T.Errors():
  T.errors(problem(), told)
EOF
done
# routes behind a need
need() {
  {
    echo 'type User is Data:'
    echo '  User{name: String}'
    echo 'def who(+name: String) -> IO(T.Reply<User>):'
    echo '  IO.pure(T.Reply<User>, T.Ok{User{name}})'
    echo 'def me(user: User) -> IO(T.Reply<String>):'
    echo '  User{name} = user'
    echo '  back(name)'
    echo 'def signed() -> T.Needs<User>:'
    echo "  T.Needs{[T.$2(T.field(\"$3\", T.text()))], ($4, \"no\"), [], who}"
    echo 'def one() -> T.Route():'
    echo "  T.route_for(User, signed(), \"GET\", \"/me\", \"me\", \"\", [$5], 200, T.text(), $6)"
  } | says "$1"
}
need 'ALL PROOFS CHECK' header Remote-User 401 '' 'user => me(user)'
need "a need's input is in the body" body user 401 '' 'user => me(user)'
need 'a path input has no {name} in the path' path user 401 '' 'user => me(user)'
need 'two header inputs have the same name' header Remote-User 401 \
  'T.header(T.field("remote-user", T.text()))' 'user => other => me(user)'
need "a refusal's status is not 400 to 599" header Remote-User 200 '' 'user => me(user)'
# a handler that takes what a need finds is no handler of a route without one
says 'observed : @user:User' <<'EOF'
type User is Data:
  User{name: String}
def me(user: User) -> IO(T.Reply<String>):
  back("ran")
def one() -> T.Route():
  T.get("/me", "me", "", [], T.text(), me)
EOF
