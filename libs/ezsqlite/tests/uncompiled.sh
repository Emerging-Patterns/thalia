#!/usr/bin/env bash
# What must not compile, each beside the same thing done right, and the reason
# that the compiler has to give for it.
cd "$(dirname "$0")/.." || exit 1
bad=0
try() { # the reason, what it is, the arguments of a query, its text, the call
  file=$(mktemp tests/try.XXXXXX.bend)
  cat > "$file" <<P
import Base
import ../main.bend as Db
def note() -> Db.Shape():
  Db.record([Db.field("id", Db.whole()), Db.field("text", Db.text())])
def query() -> Db.Query():
  Db.select([$3], note(), "$4")
def use(conn: Db.Conn) -> IO(Db.Reply(List<&2, Db.Of(note())>)):
  Db.all(query(), conn)$5
def text(+row: Db.Of(note())) -> String:
  Db.at(note(), "${6:-text}", row)
P
  said=$(bend "$file" --check-only 2>&1)
  unlink "$file"
  if grep -qF -- "$1" <<< "$said"; then echo "ok      $2"; else
    echo "FAILED  $2, not said: $1"
    echo "$said"
    bad=1
  fi
}
compiles="rely on unsafe or foreign code"
text='Db.field("text", Db.text())'
sql='SELECT * FROM notes WHERE text = :text'
try "$compiles" "as it should be" "$text" "$sql" '("text", "one")'
try 'QueryDeclaredWrong<":txet in the text is no parameter">' "a name in the text that is no parameter" "$text" "SELECT * FROM notes WHERE text = :txet" '("text", "one")'
try 'QueryDeclaredWrong<"the text has no :id">' "a parameter that the text hasn't" "$text, Db.field(\"id\", Db.whole())" "$sql" '("text", "one", "id", 1)'
try 'QueryDeclaredWrong<"a quote in the text is not closed">' "a quote that isn't closed" "$text" "$sql AND 'x" '("text", "one")'
try 'expected : String' "an argument of another type" "$text" "$sql" '("text", 5)'
try 'TheNextFieldIs<"text", "txet">' "an argument of another name" "$text" "$sql" '("txet", "one")'
try 'Next(String.eq(' "a missing argument" "$text" "$sql" ''
try 'observed : String' "one argument too many" "$text" "$sql" '("text", "one", "id", 1)'
try 'NoFieldNamed<"txet">' "a field that the row hasn't" "$text" "$sql" '("text", "one")' txet
exit $bad
