#!/usr/bin/env bash
# examples/api on the C lane, on loopback: that ezsqlite and thalia together
# compile into a server that keeps what it is given. Needs clang as CC, curl,
# and BEND_LIBSQLITE unless the system has a libsqlite3. Not evidence for any
# guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
# without a server, over a database in memory
bend examples/api/test.bend
dir=$(mktemp -d)
bend examples/api/main.bend -o "$dir/api"
at=http://127.0.0.1:18767
# serves the file, and waits until it is asked
serve() {
  "$dir/api" 18767 "$dir/notes.db" &
  api=$!
  for i in $(seq 50); do curl -s -m 5 -o /dev/null $at/notes && break; sleep 0.1; done
  kill -0 $api
}
# the status and the body of a request
asked() {
  want=$1; shift
  got=$(curl -s -m 5 -w ' %{http_code}' "$@")
  [ "$got" = "$want" ] || { echo "$*: $got, not $want" >&2; exit 1; }
}
serve
trap 'kill $api' EXIT
asked '[] 200' $at/notes
asked '{"id":1,"text":"milk"} 201' -H 'Content-Type: application/json' -d '{"text":"milk"}' $at/notes
asked '{"id":2,"text":"eggs"} 201' -H 'Content-Type: application/json' -d '{"text":"eggs"}' $at/notes
asked '{"id":2,"text":"eggs"} 200' $at/notes/2
asked '{"detail":"no such note"} 404' $at/notes/3
# the document tells of that 404
told='"404":{"description":"No such note.","content":{"application/json":{"schema":{"$ref":"#/components/schemas/HTTPRefusal"}}}}'
grep -qF "$told" <<< "$(curl -s -m 5 $at/openapi.json)"
# the notes are in the file, not in the program
kill $api
wait $api || true
serve
asked '[{"id":1,"text":"milk"},{"id":2,"text":"eggs"}] 200' $at/notes
kill $api
wait $api || true

# What the database can't do: the client gets a status and no text of the
# database's, and why goes to stderr
# runs SQL on the file from another program
sql() {
  python3 -c 'import sqlite3, sys; c = sqlite3.connect(sys.argv[1]); c.executescript(sys.argv[2]); c.commit()' "$dir/$1" "$2"
}
refused() {
  asked "{\"detail\":\"the database refused\"} $1" "${@:2}"
}
logged() {
  grep -qxF "$1" "$dir/api.err" || { cat "$dir/api.err" >&2; echo "not logged: $1" >&2; exit 1; }
}
"$dir/api" 18767 "$dir/faults.db" 2> "$dir/api.err" &
api=$!
for i in $(seq 50); do curl -s -m 5 -o /dev/null $at/notes && break; sleep 0.1; done
kill -0 $api
post=(-H 'Content-Type: application/json' -d '{"text":"milk"}' $at/notes)
# another program keeps the file busy
python3 -c 'import sqlite3, sys, time; c = sqlite3.connect(sys.argv[1], isolation_level=None); c.execute("BEGIN EXCLUSIVE"); open(sys.argv[2], "w"); time.sleep(4)' "$dir/faults.db" "$dir/held" &
holding=$!
for i in $(seq 50); do [ -e "$dir/held" ] && break; sleep 0.1; done
refused 503 "${post[@]}"
logged 'the database is busy'
wait $holding
# a row that isn't as declared: its value is in the log and not in the answer
sql faults.db "INSERT INTO notes VALUES (-7, 'x')"
refused 500 $at/notes
grep -q 'a row is not as declared.*-7' "$dir/api.err"
sql faults.db "DROP TABLE notes"
refused 500 $at/notes
logged 'database: no such table: notes'
kill $api
wait $api || true
# a stderr that takes nothing doesn't end the server
"$dir/api" 18767 "$dir/faults2.db" 2> /dev/full &
api=$!
for i in $(seq 50); do curl -s -m 5 -o /dev/null $at/notes && break; sleep 0.1; done
sql faults2.db "DROP TABLE notes"
refused 500 $at/notes
refused 500 $at/notes
kill -0 $api
kill $api
wait $api || true

# a file that doesn't open ends the program, with a status that says so
printf 'not a database %.0s' {1..100} > "$dir/other.db"
status=0
timeout 10 "$dir/api" 18767 "$dir/other.db" 2> "$dir/api.err" || status=$?
[ $status = 1 ] || { echo "a file that is no database: ended with $status" >&2; exit 1; }
logged 'not open: database: file is not a database'

# A query of seconds holds up no other request. The margin is wide: the query
# takes some 4 s, and /health has 2 s where it needs milliseconds.
bend tests/slow.bend -o "$dir/slow"
(cd "$dir" && exec ./slow) &
api=$!
at=http://127.0.0.1:18768
for i in $(seq 50); do curl -s -m 5 -o /dev/null $at/health && break; sleep 0.1; done
kill -0 $api
beside() {
  curl -s -m 100 -o "$dir/slow.txt" $at/slow &
  counting=$!
  sleep 0.3
  asked '[] 200' -m 2 $at/health
  kill -0 $counting || { echo "/slow ended before /health was asked" >&2; exit 1; }
  wait $counting
  [ "$(cat "$dir/slow.txt")" = '[{"n":30000000}]' ] || { cat "$dir/slow.txt" >&2; exit 1; }
}
beside
# once more, now that the query is known to be slow
beside
# a client that hangs up in the middle leaves the database to the next one
curl -s -m 0.5 $at/slow && exit 1
asked '[] 200' -m 2 $at/health
asked '[{"n":30000000}] 200' -m 100 $at/slow

# A stop (SIGTERM) while the WAL is emptied, with requests waiting and more
# still arriving: all that were taken are answered, and the database closes. On
# macOS a signal ends the program at once, so there is nothing to ask there.
[ "$(uname)" = Linux ] || exit 0
kill $api
wait $api || true
bend tests/stopped.bend -o "$dir/stopped"
at=http://127.0.0.1:18769
# the status of a request, to a file of its own; 000 when none came
ask() {
  curl -s -m 20 -o /dev/null -w '%{http_code}' "${@:2}" > "$dir/$run.$1.status" || true
}
wal() {
  stat -c %s "$dir/$run.db-wal"
}
# serves the app, stops it while the WAL waits to be emptied and requests wait,
# and asks on. $1 names the run, and $2 is what the app is to do. `cut` is left
# set when the server ended the program before `close` was done
stopped() {
  run=$1
  cut=
  "$dir/stopped" 18769 "$dir/$run.db" $2 > "$dir/$run.txt" 2> "$dir/$run.err" &
  api=$!
  for i in $(seq 50); do curl -s -m 5 -o /dev/null $at/nothing && break; sleep 0.1; done
  kill -0 $api
  asking=()
  # two steps that hold both readers, so that the WAL can only grow
  for i in 1 2; do ask long.$i $at/long & asking+=($!); done
  sleep 0.3
  # up to the limit: the write that gets there sets the emptying off
  for i in $(seq 30); do
    ask fill.$i -X POST $at/fill
    [ "$(wal)" -ge 67108864 ] && break
  done
  for i in 1 2 3; do
    ask count.$i $at/count & asking+=($!)
    ask marked.$i $at/marked & asking+=($!)
  done
  ask write.1 -X POST $at/note & asking+=($!)
  sleep 0.3
  [ "$(wal)" -ge 67108864 ] || { echo "$run: the WAL was not waiting to be emptied" >&2; exit 1; }
  kill -TERM $api
  for i in $(seq 20); do ask late.$i -X POST $at/note; sleep 0.02; done
  wait "${asking[@]}"
  status=0
  wait $api || status=$?
  [ $status = 0 ] || { echo "$run: ended with $status" >&2; cat "$dir/$run.txt" >&2; exit 1; }
  for f in "$dir/$run".late.*.status; do
    case "$(cat "$f")" in 200 | 000) ;; *) echo "$f: $(cat "$f")" >&2; exit 1 ;; esac
  done
  if grep -q 'not stopped in time' "$dir/$run.err"; then
    cut=yes
    return
  fi
  # every step that was waiting as the stop came has run, and the file closed
  said=$(LC_ALL=C sort "$dir/$run.txt" | uniq -c | awk '{$1=$1};1')
  [ "$said" = "$3" ] || { echo "$run:" >&2; cat "$dir/$run.txt" >&2; exit 1; }
}
trap - EXIT
trap 'kill $api 2> /dev/null || true' EXIT
want='1 after: the database is closed
1 closed
3 ran count
2 ran long
3 ran marked
1 served'
# every request taken is answered before the serve returns, and then `close`
stopped answered "" "$want"
for f in "$dir"/answered.{long,fill,count,marked,write}.*.status; do
  [ "$(cat "$f")" = 200 ] || { echo "$f: $(cat "$f"), not 200" >&2; exit 1; }
done
# The stop gives up on its requests, and `close` is asked with all of them still
# waiting and the WAL still to be emptied. The server then gives the program 1 s,
# which a loaded machine does not always make: such a run shows nothing, and is
# run again. A `close` that never ends would be cut every time.
for try in 1 2 3 4 5 6; do
  stopped outlived$try outlived "$want"
  [ -n "$cut" ] || break
  echo "outlived$try: ended by the server before close was done" >&2
done
[ -z "$cut" ] || exit 1
