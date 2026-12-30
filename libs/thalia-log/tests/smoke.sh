#!/usr/bin/env bash
# examples/demo asked, and the lines it writes read: that the clock and the
# printing do their part under ezhttp's server, and that a line is there while
# the server runs. Needs clang as CC. Not evidence for any guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend examples/demo/main.bend -o "$dir/demo"
"$dir/demo" 18769 > "$dir/log" &
demo=$!
trap 'kill $demo; rm -r "$dir"' EXIT
at=http://127.0.0.1:18769
for _ in $(seq 50); do curl -s -m 5 -o "$dir/first" $at/greet/up && break; sleep 0.1; done
curl -s -m 5 -o "$dir/body" "$at/greet/bend?token=secret" -H 'Authorization: Bearer secret'
curl -s -m 5 -o "$dir/body" -I $at/greet/bend
curl -s -m 5 -o "$dir/body" $at/nowhere
curl -s -m 5 -o "$dir/body" -X POST $at/greet/bend
curl -s -m 5 -o "$dir/body" $at/greet/a%0Ab
for _ in $(seq 50); do [ "$(wc -l < "$dir/log")" -ge 6 ] && break; sleep 0.1; done
# the time a request took differs from run to run
got=$(sed -E 's/ [0-9]+ms$/ Nms/' "$dir/log")
want='GET /greet/up 200 Nms
GET /greet/bend 200 Nms
HEAD /greet/bend 200 Nms
GET /nowhere 404 Nms
POST /greet/bend 405 Nms
GET /greet/a%0Ab 200 Nms'
[ "$got" = "$want" ] || { printf 'the lines:\n%s\nnot:\n%s\n' "$got" "$want" >&2; exit 1; }
