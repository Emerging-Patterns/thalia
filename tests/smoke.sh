#!/usr/bin/env bash
# examples/demo on the C lane, on loopback: that the library compiles into a
# server and answers through ezhttp. Needs clang as CC. Not evidence for any
# guarantee.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
bend examples/demo/main.bend -o "$dir/demo"
"$dir/demo" 18766 &
demo=$!
trap 'kill $demo' EXIT
at=http://127.0.0.1:18766
for i in $(seq 50); do curl -s -m 5 -o /dev/null $at/ && break; sleep 0.1; done
# the status and the body of a request
asked() {
  want=$1; shift
  got=$(curl -s -m 5 -w ' %{http_code}' "$@")
  [ "$got" = "$want" ] || { echo "$*: $got, not $want" >&2; exit 1; }
}
asked '{"text":"hihi","length":4} 200' "$at/echo/hi?times=2"
asked '[1,2,3] 200' "$at/count?to=3"
asked '[2,4] 200' "$at/count?to=5&only=even"
asked 'true 200' "$at/less?a=-3&b=2"
asked '"en" 200' $at/language
asked '"nl" 200' -H 'accept-LANGUAGE: nl' $at/language
asked '{"times":3,"rest":1} 200' -d '{"a":7,"b":2}' $at/divide
asked '{"detail":"b is 0"} 400' -d '{"a":7,"b":0}' $at/divide
asked '{"detail":[{"type":"extra_forbidden","loc":["body","c"],"msg":"Extra inputs are not permitted","input":1}]} 422' \
  -d '{"a":7,"b":2,"c":1}' $at/divide
asked '{"detail":"Method Not Allowed"} 405' -X DELETE $at/echo/hi
# into a file: `grep -q` would leave the pipe while curl still writes to it
curl -s -m 5 -D "$dir/head" -o "$dir/body" -X DELETE $at/echo/hi
grep -qix $'allow: HEAD, GET\r' "$dir/head"
asked '{"detail":"Not Found"} 404' $at/nothing
curl -s -m 5 $at/openapi.json | jq -e '
  (.paths | keys) == ["/count", "/divide", "/echo/{text}", "/language", "/less"]
  and (.components.schemas.Echo.required == ["text", "length"])'
