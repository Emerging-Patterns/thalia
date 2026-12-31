#!/usr/bin/env bash
# examples/api on the C lane, on loopback: that ezsqlite and thalia together
# compile into a server that keeps what it is given. Needs clang as CC, curl,
# and BEND_LIBSQLITE unless the system has a libsqlite3. Not evidence for any
# guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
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
