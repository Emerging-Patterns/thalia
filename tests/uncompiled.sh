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
