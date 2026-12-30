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
asked '{"id":1,"text":"milk"} 201' -d '{"text":"milk"}' $at/notes
asked '{"id":2,"text":"eggs"} 201' -d '{"text":"eggs"}' $at/notes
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
