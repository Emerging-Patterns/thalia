#!/usr/bin/env bash
# An API of 100 routes in one list builds and answers (tests/many.bend). Needs
# clang as CC and curl. Not evidence for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend tests/many.bend -o "$dir/many"
"$dir/many" &
many=$!
trap 'kill $many' EXIT
at=http://127.0.0.1:18768
for i in $(seq 50); do curl -s -m 5 -o /dev/null $at/ && break; sleep 0.1; done
kill -0 $many
# the status and the body of a request
asked() {
  got=$(curl -s -m 5 -w ' %{http_code}' "$at$2")
  [ "$got" = "$1" ] || { echo "$2: $got, not $1" >&2; exit 1; }
}
asked '1 200' /r0/1
asked '2 200' /r99/2
asked '{"detail":"Not Found"} 404' /r100/3
# each of them is in the document
curl -s -m 5 -o "$dir/openapi.json" $at/openapi.json
[ "$(grep -o '"operationId"' "$dir/openapi.json" | wc -l)" = 100 ]
