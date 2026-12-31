#!/usr/bin/env bash
# Ids that go round, on binaries built with the ids set near their end, as no
# program gets through 2^32 of them in a test. Needs clang as CC, and
# BEND_LIBSQLITE unless the system has a libsqlite3.
cd "$(dirname "$0")/.." || exit 1
bad=0
dir=$(mktemp -d)
for main in tests/wrap tests/edges tests/values; do
  bend $main.bend -o "$dir/${main##*/}.c" > "$dir/${main##*/}.log" 2>&1 &
done
wait
# runs a build of $1 with these ids, and holds what it says against $2
with() {
  mkdir "$dir/$3"
  if ${CC:-clang} -O1 -pthread "$dir/$1.c" -o "$dir/$3/run" -lm -ldl \
      "-DEZSQLITE_DB_IDS={0,$4}" "-DEZSQLITE_STMT_IDS={0,$5}" ${6:-} &&
    (cd "$dir/$3" && ./run > said.txt) && diff "$dir/$3/said.txt" "tests/$2.txt"; then
    echo "ok      $3"
  else
    echo "FAILED  $3"
    cat "$dir/$1.log"
    bad=1
  fi
}
# next, len, cap, first, last
# two databases and four statements in all
with wrap wrap ring 2147483648u,0,0,2147483648u,2147483649u 1,0,0,1,4
# the last ids there are
with wrap wrap_end end 4294967295u,0,0,2147483648u,4294967295u 4294967294u,0,0,1,4294967295u
# ezsqlite with no database id to spare for its writer and four readers, each
# connection keeping one statement and two ids for the others, says what it
# always says
with edges edges edges-on-few 2147483648u,0,0,2147483648u,2147483652u 1,0,0,1,7 -DSQLITE_KEPT=1
with values values values-on-few 2147483648u,0,0,2147483648u,2147483652u 1,0,0,1,7 -DSQLITE_KEPT=1
exit $bad
